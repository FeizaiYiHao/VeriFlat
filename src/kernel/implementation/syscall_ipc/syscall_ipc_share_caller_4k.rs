use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
use super::syscall_ipc_page_fault_caller::{lock_page_fault_caller, PageFaultCallerLocked};
use super::syscall_ipc_pages_lock::{ipc_pages_lock_tables_and_windows, ipc_pages_target_l2_present};
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_share_caller_4k_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_share_caller_4k_trace::*;
use super::syscall_ipc_share_caller_4k_share::{share_caller_4k_check_entry, share_caller_4k_share_and_exit};
use super::syscall_ipc_share_caller_4k_fill::share_caller_4k_fill_attempt;
use super::syscall_ipc_share_caller_4k_lock::share_caller_4k_release_tables;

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
    share_caller_4k_locked(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, source_va, target_va, range, locked, Ghost(*old(krnl)), Ghost(*old(lctx)))
}

/// Completes the caller share after the cpu, running thread, and recorded caller were locked successfully.
#[inline(always)]
fn share_caller_4k_locked(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    source_va: VAddr, target_va: VAddr, range: usize, locked: PageFaultCallerLocked, Ghost(start_k): Ghost<KernelK>, Ghost(start_lctx): Ghost<LocalContext>) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == start_lctx.cpu_id(),
        start_k.inv(),
        start_k.cpu_op.view().view()[cpu_id as int] is Trap,
        typed_lock_maps_aligned(&start_k, &start_lctx),
        old(steps).view().len() == 0,
        old(steps).snapshot_k() == start_k,
        range > 0,
        range <= usize::MAX / 4096usize,
        va_4k_valid(source_va),
        va_4k_valid(target_va),
        source_va < usize::MAX - range * 4096usize,
        target_va < usize::MAX - range * 4096usize,
        va_4k_range_valid(source_va, range),
        va_4k_range_valid(target_va, range),
        old(krnl).inv(),
        old(lctx).cpu_id() == start_lctx.cpu_id(),
        old(lctx).thread_id() == start_lctx.thread_id(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        ({
            let e = locked;
            let held = e.held_k.view();
            let old_cpu = start_k.cpu_arr.spec_index(cpu_id).view();
            let cpu_lock = old(krnl).cpu_arr.spec_index(cpu_id).view();
            let cpu = cpu_lock.view().view();
            let thread = old(krnl).thrd_mp.spec_index(e.thread_ptr).view();
            let caller = old(krnl).thrd_mp.spec_index(e.caller_ptr).view();
            &&& old(lctx).kernel_view_locking_state() is Acquire
            &&& old(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& old(lctx).container_lock_map().dom().is_empty()
            &&& old(lctx).process_lock_map().dom().is_empty()
            &&& old(lctx).thread_lock_map().dom() =~= set![e.thread_ptr, e.caller_ptr]
            &&& old(lctx).page_lock_map().dom().is_empty()
            &&& old(lctx).endpoint_lock_map().dom().is_empty()
            &&& old(lctx).scheduler_lock_map().dom().is_empty()
            &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
            &&& old(lctx).pcid_allocator_lock_map().dom().is_empty()
            &&& old(lctx).cpu_set_lock_map().dom().is_empty()
            &&& old(lctx).pagetable_lock_map().dom().is_empty()
            &&& old(lctx).iommu_table_lock_map().dom().is_empty()
            &&& old(lctx).iommu_root_table_lock_map().dom().is_empty()
            &&& old(lctx).pagetable_window_lock_map().dom().is_empty()
            &&& old(lctx).holds_no_allocator_locks(PageSize::SZ4k)
            &&& old(lctx).holds_no_allocator_locks(PageSize::SZ2m)
            &&& old(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& old(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& old(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(old(lctx).thread_lock_map(), e.thread_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(old(lctx).thread_lock_map(), e.caller_ptr, TypedLockMode::Write)
            &&& !old_cpu.locked()
            &&& cpu_lock.locking_thread() == (RwLockState::Write { thread_id: old(lctx).thread_id(), lock_id: e.cpu_lock_perm.view().lock_id() })
            &&& cpu == old_cpu.view().view() && cpu_lock.view().kernel_call_perm() is None
            &&& cpu_lock.being_killed() == old_cpu.being_killed() && cpu_lock.killer_info() == old_cpu.killer_info()
            &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == old(lctx).thread_id()
            &&& held == (KernelK { cpu_arr: held.cpu_arr, cpu_op: held.cpu_op, thrd_mp: held.thrd_mp, ..start_k })
            &&& held.cpu_op.view().view() == start_k.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
            &&& held.cpu_arr.entries_unchanged_except(&start_k.cpu_arr, cpu_id)
            &&& held.thrd_mp.unchanged_except(&start_k.thrd_mp, e.thread_ptr)
            &&& wlock_ensures(start_k.thrd_mp.spec_index(e.thread_ptr), held.thrd_mp.spec_index(e.thread_ptr), start_k.thrd_mp.lock_id_by_key(e.thread_ptr), old(lctx), e.thread_lock_perm.view())
            &&& *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, ..held })
            &&& old(krnl).thrd_mp.unchanged_except(&held.thrd_mp, e.caller_ptr)
            &&& wlock_ensures(held.thrd_mp.spec_index(e.caller_ptr), old(krnl).thrd_mp.spec_index(e.caller_ptr), held.thrd_mp.lock_id_by_key(e.caller_ptr), old(lctx), e.caller_lock_perm.view())
            &&& held.thrd_mp.spec_index(e.caller_ptr) == start_k.thrd_mp.spec_index(e.caller_ptr)
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&start_k, old(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(&start_k, old(krnl))
            &&& cpu.state is Running && !cpu_lock.being_killed()
            &&& cpu.current_process == Some(e.process_ptr) && cpu.current_thread == Some(e.thread_ptr)
            &&& old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
            &&& old(krnl).ctn_mp.dom().contains(thread.owning_container)
            &&& old(krnl).thrd_mp.dom().contains(e.thread_ptr) && !old(krnl).thrd_mp.spec_index(e.thread_ptr).being_killed()
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_proc == e.process_ptr && thread.proc_pagetable_ptr == e.pagetable
            &&& thread.caller == Some(e.caller_ptr)
            &&& thread.syscall_progress.view() is None && thread.free_quota_pending_clean() && thread.temp_alloc_clean() && thread.reserved_pcid.view() is None && !thread.exited.view()
            &&& old(krnl).thrd_mp.dom().contains(e.caller_ptr) && e.caller_ptr != e.thread_ptr && !old(krnl).thrd_mp.spec_index(e.caller_ptr).being_killed()
            &&& caller.state == (ThreadState::WAITING_REPLY { in_interrupt: true }) && caller.callee == Some(e.thread_ptr)
            &&& caller.owning_container == thread.owning_container && caller.owning_proc == e.caller_process_ptr && caller.proc_pagetable_ptr == e.caller_pagetable
            &&& caller.syscall_progress.view() is None && caller.free_quota_pending_clean() && caller.temp_alloc_clean() && caller.reserved_pcid.view() is None && !caller.exited.view()
            &&& e.caller_process_ptr != e.process_ptr
            &&& old(krnl).prc_mp.dom().contains(e.process_ptr) && !old(krnl).prc_mp.spec_index(e.process_ptr).view().zombie
            &&& old(krnl).prc_mp.spec_index(e.process_ptr).view().pagetable == e.pagetable
            &&& old(krnl).prc_mp.dom().contains(e.caller_process_ptr) && !old(krnl).prc_mp.spec_index(e.caller_process_ptr).view().zombie
            &&& old(krnl).prc_mp.spec_index(e.caller_process_ptr).view().pagetable == e.caller_pagetable
            &&& old(krnl).prc_mp.spec_index(e.caller_process_ptr).view_rodata().view().owning_container == thread.owning_container
            &&& e.pagetable != e.caller_pagetable
            &&& old(krnl).pt_mp.dom().contains(e.pagetable) && old(krnl).pt_mp.spec_index(e.pagetable).view().higher.proc_ptr == e.process_ptr
            &&& old(krnl).pt_mp.dom().contains(e.caller_pagetable) && old(krnl).pt_mp.spec_index(e.caller_pagetable).view().higher.proc_ptr == e.caller_process_ptr
        }),
    ensures
        final(lctx).cpu_id() == start_lctx.cpu_id(),
        final(krnl).inv(),
        final(lctx).kernel_view_locking_state() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        share_caller_4k_syscall_post(kernel_k_to_kernel_u(start_k), final(steps).view(), cpu_id, source_va, target_va, range, ret),
{
    hide(Set::is_empty);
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
    let ghost tables_lctx = *lctx;
    let user = source_user && target_user;
    let (tables, Ghost(found)) = if user {
        share_caller_4k_check_entry(&*krnl, &source_range, &target_range, source_pagetable, target_pagetable, Ghost(ctn_ptr), Tracked(&*lctx), Tracked(&source_perm), Tracked(&target_perm))
    } else { (RetValueType::ErrorIpcRangeNotUser, Ghost(None)) };
    let passed = match tables { RetValueType::Success => true, _ => false };
    let present = passed && ipc_pages_target_l2_present(&*krnl, &target_range, target_pagetable, Tracked(&*lctx), Tracked(&target_perm));
    proof {
        krnl.default_pagetable_wf_at(source_pagetable); krnl.default_pagetable_wf_at(target_pagetable);
    }
    if present {
        return share_caller_4k_read_success(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(source_va), Ghost(target_va), Ghost(range), &source_range, &target_range,
            Ghost(prc_ptr), thrd_ptr, caller_ptr, caller_process, ctn_ptr, source_pagetable, target_pagetable, Tracked(cpu_perm), Tracked(thread_perm), Tracked(caller_perm),
            Tracked(source_perm), Tracked(target_perm), Tracked(source_windows), Tracked(target_windows), Ghost(start_k), Ghost(start_lctx), Ghost(held_k), Ghost(locked_k), Ghost(found));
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
    share_caller_4k_release_tables(krnl, &source_range, &target_range, source_pagetable, target_pagetable, cpu_id, user, false, Tracked(&mut *lctx),
        Tracked(source_perm), Tracked(target_perm), Tracked(source_windows), Tracked(target_windows));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&locked_k, krnl) && kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), krnl)) by {
            kernel_cpu_process_thread_nonlock_fields_unchanged_transitive(&locked_k, &tables_k, krnl); kernel_cpu_process_thread_nonlock_fields_unchanged_transitive(&start_k, &locked_k, krnl);
        };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&locked_k, krnl) && kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl)) by {
            kernel_container_nonlock_fields_and_quotas_unchanged_transitive(&locked_k, &tables_k, krnl); kernel_container_nonlock_fields_and_quotas_unchanged_transitive(&start_k, &locked_k, krnl);
        };
        assert(kernel_endpoint_nonlock_fields_unchanged(locked_k.ep_mp, krnl.ep_mp)) by { kernel_endpoint_nonlock_fields_unchanged_transitive(locked_k.ep_mp, tables_k.ep_mp, krnl.ep_mp); };
        assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).lower.pagetable_window_locks =~= whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), source_pagetable).lower.pagetable_window_locks);
        assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).lower.pagetable_window_locks =~= whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), target_pagetable).lower.pagetable_window_locks);
    }
    let ghost hold_k = *krnl;
    if passed {
        proof {
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&locked_k, &*krnl);
            share_caller_4k_hold_step_pre_from_k(&start_k, cpu_id, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable, source_range, target_range);
            kernel_cpu_thread_lock_states_changed_implies_u_step(&start_k, &held_k, &start_lctx, cpu_id, thrd_ptr, None);
            kernel_thread_and_pagetable_lock_modes_and_progress_changed_implies_u_step(&held_k, &locked_k, caller_ptr, caller_process, target_pagetable, thrd_ptr);
            share_caller_4k_hold_step_from_u(&start_k, &held_k, &locked_k, kernel_k_to_kernel_u(hold_k), cpu_id, thrd_ptr, caller_ptr, caller_process, target_pagetable);
            krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
            share_caller_4k_trace_hold_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(start_k), kernel_k_to_kernel_u(hold_k), cpu_id, source_range, target_range);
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
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { kernel_cpu_process_thread_nonlock_fields_unchanged_transitive(&start_k, &hold_k, &*krnl); };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { kernel_container_nonlock_fields_and_quotas_unchanged_transitive(&start_k, &hold_k, &*krnl); };
    }
    release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(thread_perm), Tracked(cpu_perm));
    proof {
        assert_seqs_equal!(krnl.cpu_op.view().view(), start_k.cpu_op.view().view());
        share_caller_4k_read_rejection_result_from_k(&start_k, &tables_k, &tables_lctx, &*krnl, &*steps, old(steps).view(), cpu_id, source_va, target_va, range,
            source_range, target_range, thrd_ptr, caller_ptr, ctn_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable, tables, found);
    }
    tables
}

/// After the read-phase checks pass with every target page resolving to an L1 page: enters to read, shares every page, and releases all held locks.
#[inline(always)]
fn share_caller_4k_read_success(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, Ghost(source_va): Ghost<VAddr>,
    Ghost(target_va): Ghost<VAddr>, Ghost(range): Ghost<usize>, source_range: &VaRange4K, target_range: &VaRange4K, Ghost(prc_ptr): Ghost<RwLockProcessPtr>,
    thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, caller_process: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot,
    Tracked(cpu_perm): Tracked<LockPerm>, Tracked(thread_perm): Tracked<LockPerm>, Tracked(caller_perm): Tracked<LockPerm>,
    Tracked(source_perm): Tracked<LockPerm>, Tracked(target_perm): Tracked<LockPerm>, Tracked(source_windows): Tracked<Map<WindowVa, LockPerm>>,
    Tracked(target_windows): Tracked<Map<WindowVa, LockPerm>>, Ghost(start_k): Ghost<KernelK>, Ghost(start_lctx): Ghost<LocalContext>, Ghost(held_k): Ghost<KernelK>,
    Ghost(locked_k): Ghost<KernelK>, Ghost(found): Ghost<Option<(L4Index, L3Index, L2Index, L1Index)>>,
) -> (ret: RetValueType)
    requires
        old(krnl).inv(),
        old(steps).snapshot_k() == start_k,
        old(steps).view().len() == 0,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        range > 0,
        *source_range == spec_va_range_4k(source_va, range),
        *target_range == spec_va_range_4k(target_va, range),
        source_range.wf(),
        target_range.wf(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr, caller_ptr],
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
        cpu_perm.state() is WriteLock,
        cpu_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thread_id: old(lctx).thread_id(), lock_id: cpu_perm.lock_id() }),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        thread_perm.state() is WriteLock,
        thread_perm.thread_id() == old(lctx).thread_id(),
        thread_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        caller_perm.state() is WriteLock,
        caller_perm.thread_id() == old(lctx).thread_id(),
        caller_perm.lock_id() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(thrd_ptr) && !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().proc_pagetable_ptr == source_pagetable,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_clean(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.dom().contains(caller_ptr) && caller_ptr != thrd_ptr && !old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_proc == caller_process,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_container == ctn_ptr,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().proc_pagetable_ptr == target_pagetable,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_clean(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_clean(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().reserved_pcid.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        prc_ptr != caller_process,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr) && old(krnl).prc_mp.dom().contains(caller_process),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie && !old(krnl).prc_mp.spec_index(caller_process).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pagetable == source_pagetable,
        old(krnl).prc_mp.spec_index(caller_process).view().pagetable == target_pagetable,
        source_pagetable != target_pagetable,
        old(krnl).pt_mp.dom().contains(source_pagetable) && old(krnl).pt_mp.dom().contains(target_pagetable),
        old(krnl).pt_mp.spec_index(source_pagetable).view().higher.proc_ptr == prc_ptr,
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.proc_ptr == caller_process,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Read),
        source_perm.state() is ReadLock,
        source_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_perm),
        target_perm.state() is ReadLock,
        target_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(target_pagetable).read_lock_perm_match(&target_perm),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && target_windows.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_owner(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thread_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).lock_id() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                ==> target_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger target_windows.dom().contains(w)] target_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& target_windows.index(w).state() is WriteLock
                &&& target_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_owner(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thread_id: target_windows.index(w).thread_id(), lock_id: target_windows.index(w).lock_id() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& old(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(va)
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& old(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(old(krnl), source_pagetable, ctn_ptr, source_range),
        share_caller_4k_check_result_k(old(krnl), old(lctx), source_range, target_range, source_pagetable, target_pagetable, ctn_ptr, RetValueType::Success, found),
        start_k.inv(),
        start_k.cpu_op.view().view()[cpu_id as int] is Trap,
        typed_lock_maps_aligned(&start_k, &start_lctx),
        !start_k.cpu_arr.spec_index(cpu_id).view().locked(),
        held_k == (KernelK { cpu_arr: held_k.cpu_arr, cpu_op: held_k.cpu_op, thrd_mp: held_k.thrd_mp, ..start_k }),
        held_k.cpu_op.view().view() == start_k.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        held_k.cpu_arr.entries_unchanged_except(&start_k.cpu_arr, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == start_k.cpu_arr.spec_index(cpu_id).view().view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == start_k.cpu_arr.spec_index(cpu_id).view().being_killed(),
        held_k.thrd_mp.unchanged_except(&start_k.thrd_mp, thrd_ptr),
        wlock_ensures(start_k.thrd_mp.spec_index(thrd_ptr), held_k.thrd_mp.spec_index(thrd_ptr), start_k.thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_perm),
        locked_k == (KernelK { thrd_mp: locked_k.thrd_mp, ..held_k }),
        locked_k.thrd_mp.unchanged_except(&held_k.thrd_mp, caller_ptr),
        wlock_ensures(held_k.thrd_mp.spec_index(caller_ptr), locked_k.thrd_mp.spec_index(caller_ptr), held_k.thrd_mp.lock_id_by_key(caller_ptr), old(lctx), caller_perm),
        held_k.thrd_mp.spec_index(caller_ptr) == start_k.thrd_mp.spec_index(caller_ptr),
        *old(krnl) == (KernelK { pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, ..locked_k }),
        old(krnl).pt_mp.dom() == locked_k.pt_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.spec_index(p)]
            locked_k.pt_mp.dom().contains(p) && p != source_pagetable && p != target_pagetable ==> old(krnl).pt_mp.spec_index(p) == locked_k.pt_mp.spec_index(p),
        old(krnl).pt_lower.view() =~= locked_k.pt_lower.view().insert(source_pagetable, old(krnl).pt_lower.view().spec_index(source_pagetable))
            .insert(target_pagetable, old(krnl).pt_lower.view().spec_index(target_pagetable)),
        old(krnl).pt_mp.spec_index(source_pagetable).view() == locked_k.pt_mp.spec_index(source_pagetable).view(),
        old(krnl).pt_mp.spec_index(target_pagetable).view() == locked_k.pt_mp.spec_index(target_pagetable).view(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k() == whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), source_pagetable).mapping_4k(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_2m() == whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), source_pagetable).mapping_2m(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_1g() == whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), source_pagetable).mapping_1g(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k() == whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), target_pagetable).mapping_4k(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_2m() == whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), target_pagetable).mapping_2m(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_1g() == whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), target_pagetable).mapping_1g(),
        !(locked_k.pt_mp.spec_index(source_pagetable).locking_thread() is Write),
        !(locked_k.pt_mp.spec_index(target_pagetable).locking_thread() is Write),
        old(krnl).pt_mp.spec_index(source_pagetable).lock_state_u() == locked_k.pt_mp.spec_index(source_pagetable).lock_state_u().with_reader(cpu_id),
        old(krnl).pt_mp.spec_index(target_pagetable).lock_state_u() == locked_k.pt_mp.spec_index(target_pagetable).lock_state_u().with_reader(cpu_id),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), source_pagetable).lower.pagetable_window_locks, *source_range, cpu_id),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), target_pagetable).lower.pagetable_window_locks, *target_range, cpu_id),
        pagetable_range_windows_unlocked(whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), source_pagetable).lower.pagetable_window_locks, *source_range),
        pagetable_range_windows_unlocked(whole_pagetable(locked_k.pt_mp, locked_k.pt_lower.view(), target_pagetable).lower.pagetable_window_locks, *target_range),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).kernel_view_locking_state() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view().len() >= 2,
        share_caller_4k_syscall_trace(final(steps).view(), cpu_id, source_va, target_va, range, Mmap4kPhase::Read),
        ret is Success,
{
    let ghost tables_k = *krnl;
    let ghost tables_lctx = *lctx;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0, directory: Mmap4kDirectory::None,
        origin: Share4kOrigin::ShareCaller4k })), Tracked(&*lctx), Tracked(&thread_perm));
    let ghost entered_k = *krnl;
    proof {
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        assert(share_caller_4k_trace_after_enter(steps.view(), cpu_id, *source_range, *target_range, Mmap4kPhase::Read)) by {
            share_caller_4k_checked_tables_result_from_k(&tables_k, &tables_lctx, ctn_ptr, cpu_id, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable,
                *source_range, *target_range, RetValueType::Success, found);
            share_caller_4k_enter_step_pre_from_k(&start_k, &tables_k, cpu_id, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable, *source_range,
                *target_range, Mmap4kPhase::Read);
            kernel_cpu_thread_lock_states_changed_implies_u_step(&start_k, &held_k, &start_lctx, cpu_id, thrd_ptr, None);
            assert(held_k.pt_lower.view().insert(target_pagetable, held_k.pt_lower.view().spec_index(target_pagetable)) =~= held_k.pt_lower.view()) by {
                pagetable_lower_wf_at(locked_k.pt_mp, locked_k.pt_lower.view(), target_pagetable);
            };
            kernel_thread_and_pagetable_lock_modes_and_progress_changed_implies_u_step(&held_k, &locked_k, caller_ptr, caller_process, target_pagetable, thrd_ptr);
            kernel_pagetable_pair_rlocked_and_progress_changed_implies_u_step(&locked_k, &entered_k, cpu_id, false, prc_ptr, caller_process, source_pagetable, target_pagetable, thrd_ptr);
            share_caller_4k_enter_step_from_u(&start_k, &held_k, &locked_k, &entered_k, cpu_id, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable,
                *source_range, *target_range);
            share_caller_4k_trace_enter_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(start_k), kernel_k_to_kernel_u(entered_k), cpu_id, *source_range, *target_range,
                Mmap4kPhase::Read);
        };
        va_range_2m_windows_contains_window_of_first_n_pages(*source_range, range as int); va_range_2m_windows_contains_window_of_first_n_pages(*target_range, range as int);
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
        assert(share_mapping_4k_range_owner_compatible(&*krnl, source_pagetable, ctn_ptr, source_range)) by {
            container_thread_wf_uppertree_at(tables_k.ctn_mp, tables_k.thrd_mp, caller_ptr); container_thread_wf_uppertree_at(krnl.ctn_mp, krnl.thrd_mp, caller_ptr);
            container_uppertree_seq_wf_implies_ancestors_in_dom(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr);
        };
    }
    let ghost entered = steps.view();
    share_caller_4k_share_and_exit(krnl, source_range, target_range, cpu_id, Ghost(prc_ptr), thrd_ptr, caller_ptr, caller_process, ctn_ptr, source_pagetable, target_pagetable,
        Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(cpu_perm), Tracked(thread_perm), Tracked(caller_perm), Tracked(source_perm), Tracked(target_perm),
        Tracked(source_windows), Tracked(target_windows), Ghost(source_va), Ghost(target_va), Ghost(range), Ghost(Mmap4kPhase::Read), Ghost(false), Ghost(entered), Ghost(start_k));
    RetValueType::Success
}
} // verus!
