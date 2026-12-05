use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
use super::syscall_ipc_page_fault_caller::lock_page_fault_caller;
use super::syscall_ipc_pages_lock::{ipc_pages_lock_tables_and_windows, ipc_pages_target_l2_present, ipc_pages_unlock_pair_windows};
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_share_caller_4k_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_share_caller_4k_trace::*;
use super::syscall_ipc_share_caller_4k_share::{share_caller_4k_check, share_caller_4k_share_and_exit};
use super::syscall_ipc_share_caller_4k_fill::share_caller_4k_fill_attempt;

verus! {
/// `share_caller_4k(source_va, target_va, range)`: map the `range` 4K pages that the running thread's process maps at `source_va` also
/// at `target_va` in the process of the thread's recorded caller, a thread of another process of its container blocked by the page-fault
/// entry, charging missing page tables of that process to the caller's 4K quota; the caller stays blocked. The call write-locks the
/// cpu, the running thread and the caller once, locks both page tables (the caller's for reading, or for writing after a hold step when
/// a target page lacks its L3, L2, or L1 page) and the existing windows of both ranges, and shares the pages. The caller's quota is
/// checked only on the write attempt, and only when that attempt still finds a page-table page missing. A rejection before the hold
/// step records no step. A rejection is `share_caller_4k_syscall_result` at entry or at the start of the fill attempt, as determined
/// by the trace. The success trace records the state at the start of the successful attempt.
pub fn syscall_share_caller_4k(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, source_va: VAddr,
    target_va: VAddr, range: usize) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).view().len() == 0,
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).kernel_view_locking_state() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        share_caller_4k_syscall_post(kernel_k_to_kernel_u(*old(krnl)), final(steps).view(), cpu_id, source_va, target_va, range, ret),
{
    if range == 0 || range > usize::MAX / 4096usize || !va_4k_valid(source_va) || !va_4k_valid(target_va) {
        proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx); }
        return RetValueType::Error;
    }
    let span = range * 4096usize;
    if source_va >= usize::MAX - span || !va_4k_range_valid(source_va, range) || target_va >= usize::MAX - span || !va_4k_range_valid(target_va, range) {
        proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx); }
        return RetValueType::Error;
    }
    let locked = match lock_page_fault_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id) {
        Ok(locked) => locked,
        Err(r) => return r,
    };
    let ghost held_k = locked.held_k.view();
    let ghost locked_k = *krnl;
    let ghost locked_lctx = *lctx;
    let ghost prc_ptr = locked.process_ptr;
    let thrd_ptr = locked.thread_ptr;
    let source_pagetable = locked.pagetable;
    let caller_ptr = locked.caller_ptr;
    let caller_process = locked.caller_process_ptr;
    let target_pagetable = locked.caller_pagetable;
    let Tracked(cpu_perm) = locked.cpu_lock_perm;
    let Tracked(thread_perm) = locked.thread_lock_perm;
    let Tracked(caller_perm) = locked.caller_lock_perm;
    proof {
        assert(krnl.thrd_mp.perms_wf() && krnl.thrd_mp.spec_index(thrd_ptr).is_init()) by { thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp); thread_perms_wf_at(krnl.thrd_mp, thrd_ptr); };
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr);
        assert({
            &&& krnl.pt_mp.spec_index(source_pagetable).locking_thread() is Read
                ==> !krnl.pt_mp.spec_index(source_pagetable).locking_thread()->Read_reader_map.dom().is_empty()
            &&& krnl.pt_mp.spec_index(target_pagetable).locking_thread() is Read
                ==> !krnl.pt_mp.spec_index(target_pagetable).locking_thread()->Read_reader_map.dom().is_empty()
        }) by {
            pagetable_perms_wf_at(krnl.pt_mp, source_pagetable);
            pagetable_perms_wf_at(krnl.pt_mp, target_pagetable);
        };
        assert(held_k.pt_lower.view().insert(target_pagetable, held_k.pt_lower.view().spec_index(target_pagetable)) =~= held_k.pt_lower.view()) by {
            pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
        };
    }
    let ctn_ptr = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_perm)).owning_container;
    let source_range = VaRange4K::new(source_va, range);
    let target_range = VaRange4K::new(target_va, range);
    let (source_user, target_user, Tracked(source_perm), Tracked(target_perm), Tracked(source_windows), Tracked(target_windows)) =
        ipc_pages_lock_tables_and_windows::<false>(krnl, cpu_id, &source_range, &target_range, source_pagetable, target_pagetable, Tracked(&mut *lctx));
    let ghost tables_k = *krnl;
    let user = source_user && target_user;
    let (tables, Ghost(found)) = if user {
        share_caller_4k_check(&*krnl, &source_range, &target_range, source_pagetable, target_pagetable, Ghost(ctn_ptr), Tracked(&*lctx), Tracked(&source_perm), Tracked(&target_perm))
    } else { (RetValueType::ErrorIpcRangeNotUser, Ghost(None)) };
    let passed = match tables { RetValueType::Success => true, _ => false };
    let present = passed && ipc_pages_target_l2_present(&*krnl, &target_range, target_pagetable, Tracked(&*lctx), Tracked(&target_perm));
    proof {
        share_caller_4k_tables_result_from_k(&*krnl, cpu_id, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable, source_range, target_range,
            tables, found);
        krnl.default_pagetable_wf_at(source_pagetable); krnl.default_pagetable_wf_at(target_pagetable);
    }
    if present {
        krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::Share4k { source_range, target_range, shared: 0, directory: Mmap4kDirectory::None,
            origin: Share4kOrigin::ShareCaller4k })), Tracked(&*lctx), Tracked(&thread_perm));
        let ghost entered_k = *krnl;
        proof {
            share_caller_4k_enter_step_pre_from_k(&*old(krnl), &tables_k, cpu_id, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable, source_range,
                target_range, Mmap4kPhase::Read);
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
            krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
            kernel_cpu_thread_lock_states_changed_implies_u_step(&*old(krnl), &held_k, &*old(lctx), cpu_id, thrd_ptr, None);
            kernel_thread_and_pagetable_lock_modes_and_progress_changed_implies_u_step(&held_k, &locked_k, caller_ptr, caller_process, target_pagetable, thrd_ptr);
            kernel_pagetable_pair_rlocked_and_progress_changed_implies_u_step(&locked_k, &entered_k, cpu_id, false, prc_ptr, caller_process, source_pagetable, target_pagetable, thrd_ptr);
            share_caller_4k_enter_step_from_u(&*old(krnl), &held_k, &locked_k, &entered_k, cpu_id, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable,
                source_range, target_range);
            share_caller_4k_trace_enter_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(entered_k), cpu_id, source_range, target_range,
                Mmap4kPhase::Read);
            va_range_2m_windows_contains_window_of_first_n_pages(source_range, range as int); va_range_2m_windows_contains_window_of_first_n_pages(target_range, range as int);
            assert({
                &&& krnl.prc_mp.dom().contains(prc_ptr)
                &&& krnl.prc_mp.dom().contains(caller_process)
                &&& !krnl.prc_mp.spec_index(prc_ptr).view().zombie
                &&& !krnl.prc_mp.spec_index(caller_process).view().zombie
                &&& krnl.prc_mp.spec_index(prc_ptr).view().pagetable == source_pagetable
                &&& krnl.prc_mp.spec_index(caller_process).view().pagetable == target_pagetable
                &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_container == ctn_ptr
                &&& krnl.prc_mp.spec_index(caller_process).view_rodata().view().owning_container == ctn_ptr
                &&& krnl.pt_mp.dom().contains(source_pagetable)
                &&& krnl.pt_mp.dom().contains(target_pagetable)
                &&& krnl.pt_mp.spec_index(source_pagetable).view().higher.proc_ptr == prc_ptr
                &&& krnl.pt_mp.spec_index(target_pagetable).view().higher.proc_ptr == caller_process
            }) by {
                process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
                process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr);
                process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
                process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, caller_process);
            };
            assert(share_mapping_4k_range_owner_compatible(&*krnl, source_pagetable, ctn_ptr, &source_range)) by {
                container_thread_wf_uppertree_at(tables_k.ctn_mp, tables_k.thrd_mp, caller_ptr); container_thread_wf_uppertree_at(krnl.ctn_mp, krnl.thrd_mp, caller_ptr);
                container_uppertree_seq_wf_implies_ancestors_in_dom(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr);
            };
        }
        let ghost entered = steps.view();
        share_caller_4k_share_and_exit(krnl, &source_range, &target_range, cpu_id, Ghost(prc_ptr), thrd_ptr, caller_ptr, caller_process, ctn_ptr, source_pagetable, target_pagetable,
            Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(cpu_perm), Tracked(thread_perm), Tracked(caller_perm), Tracked(source_perm), Tracked(target_perm),
            Tracked(source_windows), Tracked(target_windows), Ghost(source_va), Ghost(target_va), Ghost(range), Ghost(Mmap4kPhase::Read), Ghost(false), Ghost(entered), Ghost(*old(krnl)));
        return RetValueType::Success;
    }
    if user {
        ipc_pages_unlock_pair_windows::<false>(krnl, &source_range, &target_range, source_pagetable, target_pagetable, Tracked(&mut *lctx), Tracked(&source_perm),
            Tracked(&target_perm), Tracked(source_windows), Tracked(target_windows));
    }
    proof {
        if locked_k.pt_mp.spec_index(source_pagetable).locking_thread() is Read {
            let readers = locked_k.pt_mp.spec_index(source_pagetable).locking_thread()->Read_reader_map;
            assert(readers.insert(lctx.thread_id(), source_perm.lock_id()).remove(lctx.thread_id()) =~= readers) by {
                locked_k.pt_mp.typed_lock_map_aligned_locked_at(locked_lctx.pagetable_lock_map(), locked_lctx.thread_id(), source_pagetable);
            };
        }
        if locked_k.pt_mp.spec_index(target_pagetable).locking_thread() is Read {
            let readers = locked_k.pt_mp.spec_index(target_pagetable).locking_thread()->Read_reader_map;
            assert(readers.insert(lctx.thread_id(), target_perm.lock_id()).remove(lctx.thread_id()) =~= readers) by {
                locked_k.pt_mp.typed_lock_map_aligned_locked_at(locked_lctx.pagetable_lock_map(), locked_lctx.thread_id(), target_pagetable);
            };
        }
    }
    krnl.runlock_pagetable(cpu_id, source_pagetable, Tracked(&mut *lctx), Tracked(source_perm));
    krnl.runlock_pagetable(cpu_id, target_pagetable, Tracked(&mut *lctx), Tracked(target_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&locked_k, krnl) && kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), krnl)) by {
            broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
        };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&locked_k, krnl) && kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl)) by {
            broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive;
        };
        assert(kernel_endpoint_nonlock_fields_unchanged(locked_k.ep_mp, krnl.ep_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
        assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).lower.pagetable_window_locks =~= whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), source_pagetable).lower.pagetable_window_locks);
        assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).lower.pagetable_window_locks =~= whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), target_pagetable).lower.pagetable_window_locks);
    }
    if passed {
        let ghost hold_k = *krnl;
        proof {
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&locked_k, &*krnl);
            share_caller_4k_hold_step_pre_from_k(&*old(krnl), cpu_id, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable, source_range, target_range);
            kernel_cpu_thread_lock_states_changed_implies_u_step(&*old(krnl), &held_k, &*old(lctx), cpu_id, thrd_ptr, None);
            kernel_thread_and_pagetable_lock_modes_and_progress_changed_implies_u_step(&held_k, &locked_k, caller_ptr, caller_process, target_pagetable, thrd_ptr);
            share_caller_4k_hold_step_from_u(&*old(krnl), &held_k, &locked_k, kernel_k_to_kernel_u(hold_k), cpu_id, thrd_ptr, caller_ptr, caller_process, target_pagetable);
            krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
            share_caller_4k_trace_hold_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(hold_k), cpu_id, source_range, target_range);
            assert({
                &&& krnl.prc_mp.dom().contains(prc_ptr)
                &&& krnl.prc_mp.dom().contains(caller_process)
                &&& !krnl.prc_mp.spec_index(prc_ptr).view().zombie
                &&& !krnl.prc_mp.spec_index(caller_process).view().zombie
                &&& krnl.prc_mp.spec_index(prc_ptr).view().pagetable == source_pagetable
                &&& krnl.prc_mp.spec_index(caller_process).view().pagetable == target_pagetable
                &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_container == ctn_ptr
                &&& krnl.prc_mp.spec_index(caller_process).view_rodata().view().owning_container == ctn_ptr
                &&& krnl.pt_mp.dom().contains(source_pagetable)
                &&& krnl.pt_mp.dom().contains(target_pagetable)
                &&& krnl.pt_mp.spec_index(source_pagetable).view().higher.proc_ptr == prc_ptr
                &&& krnl.pt_mp.spec_index(target_pagetable).view().higher.proc_ptr == caller_process
            }) by {
                process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
                process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr);
                process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
                process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, caller_process);
            };
            krnl.default_pagetable_wf_at(source_pagetable); krnl.default_pagetable_wf_at(target_pagetable);
        }
        return share_caller_4k_fill_attempt(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(source_va), Ghost(target_va), Ghost(range), &source_range,
            &target_range, Ghost(prc_ptr), thrd_ptr, caller_ptr, caller_process, ctn_ptr, source_pagetable, target_pagetable, Tracked(cpu_perm), Tracked(thread_perm), Tracked(caller_perm));
    }
    krnl.wunlock_thread(caller_ptr, Tracked(&mut *lctx), Tracked(caller_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(thread_perm), Tracked(cpu_perm));
    proof {
        assert_seqs_equal!(krnl.cpu_op.view().view(), old(krnl).cpu_op.view().view());
        kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&*old(krnl), &*krnl);
        share_caller_4k_result_from_k(&*old(krnl), &tables_k, cpu_id, source_va, target_va, range, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable,
            Mmap4kPhase::Read, tables, tables);
    }
    tables
}
} // verus!
