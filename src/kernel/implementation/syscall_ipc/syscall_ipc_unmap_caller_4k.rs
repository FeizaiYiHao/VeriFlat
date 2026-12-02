use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{other_threads_holdings_kept, kernel_invariant_implies_other_threads_holdings_kept_reflexive, step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept};
use super::syscall_ipc_page_fault_caller::lock_page_fault_caller;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_unmap_caller_4k_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_unmap_caller_4k_trace::*;
use super::syscall_ipc_unmap_caller_4k_exit::unmap_caller_4k_release_and_exit;

verus! {
/// `unmap_caller_4k(va, range)`: unmap the `range` 4K pages mapped at `va` in the process of the running thread's recorded caller, a
/// thread of another process of its container blocked by the page-fault entry; the caller stays blocked. Success records an entering
/// step that write-locks the cpu, the thread and the caller, read-locks the caller's page table and write-locks the range's existing 2M
/// windows; one step per cleared leaf, flushed cpu TLB, recorded flush, or quota refund to the running thread or its container chain;
/// and an exiting step that releases them all.
/// Failure records no step. The result is `unmap_caller_4k_syscall_result` of the state at entry.
pub fn syscall_unmap_caller_4k(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, range: usize)
    -> (ret: RetValueType)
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
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
        ret == unmap_caller_4k_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range),
        !(ret is Success) ==> final(steps).view().len() == 0,
        ret is Success ==> unmap_caller_4k_syscall_trace(final(steps).view(), cpu_id, va, range),
{
    broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if range == 0 || range > usize::MAX / 4096usize || !va_4k_valid(va) {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); kernel_invariant_implies_other_threads_holdings_kept_reflexive(*krnl, lctx.thread_id()); steps.end_kernel_step_unchanged(&*krnl, &*lctx); }
        return RetValueType::Error;
    }
    let span = range * 4096usize;
    if va >= usize::MAX - span || !va_4k_range_valid(va, range) {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); kernel_invariant_implies_other_threads_holdings_kept_reflexive(*krnl, lctx.thread_id()); steps.end_kernel_step_unchanged(&*krnl, &*lctx); }
        return RetValueType::Error;
    }
    let locked = match lock_page_fault_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id) {
        Ok(locked) => locked,
        Err(r) => return r,
    };
    let ghost held_k = locked.held_k.view();
    let ghost thrd_prc = locked.process_ptr;
    let thrd_ptr = locked.thread_ptr;
    let caller_ptr = locked.caller_ptr;
    let prc_ptr = locked.caller_process_ptr;
    let pagetable = locked.caller_pagetable;
    let Tracked(cpu_perm) = locked.cpu_lock_perm;
    let Tracked(thread_perm) = locked.thread_lock_perm;
    let Tracked(caller_perm) = locked.caller_lock_perm;
    let va_range = VaRange4K::new(va, range);
    assert(krnl.prc_mp.view().spec_index(prc_ptr).is_init() && krnl.prc_mp.view().spec_index(prc_ptr).addr() == prc_ptr) by { process_perms_wf_at(krnl.prc_mp, prc_ptr); };
    let process = krnl.prc_mp.borrow_rodata(prc_ptr).borrow();
    let cr3 = process.cr3;
    let pcid = process.pcid;
    assert({
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().pagetable == pagetable
        &&& krnl.pt_mp.spec_index(pagetable).view().higher.cr3 == cr3
        &&& krnl.pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid)
        &&& page_ptr_valid(cr3)
        &&& pcid_valid(pcid)
        &&& pcid != KERNEL_DEFAULT_PCID
    }) by {
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); process_perms_wf_at(krnl.prc_mp, prc_ptr);
        process_pcid_allocator_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_allc_mp, prc_ptr); pagetable_perms_wf_at(krnl.pt_mp, pagetable);
        krnl.pt_mp.spec_index(pagetable).view().higher.table_pages_wf_cr3_at();
    };
    proof {
        krnl.pt_mp.typed_lock_map_aligned_locked_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
        pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_perms_wf_at(krnl.pt_mp, pagetable); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
    }
    let Tracked(pagetable_perm) = krnl.rlock_pagetable(cpu_id, pagetable, Tracked(&mut *lctx));
    assert(krnl.pt_mp.perms_wf()) by { pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); };
    let pt = krnl.pt_mp.borrow_typed(pagetable, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(&pagetable_perm));
    let indices = va2index(va);
    let l4_ok = pt.higher.kernel_l4_end <= indices.0;
    proof { assert(va_range == spec_va_range_4k(va, range)) by { va_range.wf_implies_view_index_is_start_plus_offset(); }; }
    if l4_ok {
        let Tracked(window_perms) = krnl.lock_pagetable_range_existing_windows::<false>(pagetable, &va_range, Tracked(&pagetable_perm), Tracked(&mut *lctx));
        let (present, ram) = share_mapping_4k_source_precheck(krnl, &va_range, pagetable, Tracked(&*lctx), Tracked(&pagetable_perm));
        if present && ram {
            proof { va_range_2m_windows_contains_window_of_first_n_pages(va_range, range as int); }
            proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            unmap_caller_4k_unmap_and_finish(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(va), Ghost(range), &va_range, Ghost(thrd_prc), thrd_ptr, caller_ptr,
                Ghost(prc_ptr), pagetable, cr3, pcid, Ghost(*old(lctx)), Ghost(held_k), Tracked(cpu_perm), Tracked(thread_perm), Tracked(caller_perm), Tracked(pagetable_perm),
                Tracked(window_perms));
            return RetValueType::Success;
        }
        krnl.unlock_pagetable_range_existing_windows::<false>(pagetable, &va_range, Tracked(&pagetable_perm), Tracked(&mut *lctx), Tracked(window_perms));
        proof {
            assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).lower.pagetable_window_locks =~= whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.pagetable_window_locks);
        }
    }
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
    unmap_caller_4k_unlock_all_rejected(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, caller_ptr, pagetable, Ghost(held_k), Tracked(cpu_perm),
        Tracked(thread_perm), Tracked(caller_perm), Tracked(pagetable_perm));
    proof { unmap_caller_4k_result_from_k(&*old(krnl), cpu_id, va, range, caller_ptr, RetValueType::Error); }
    RetValueType::Error
}

/// With cpu `cpu_id` and its running thread write-held since `held`, the thread's recorded caller `caller_ptr` write-held since,
/// and the page table `pagetable` of the caller's process read-held, with no window held and no mapping or window lock changed since
/// the entry snapshot: releases all four locks and records no step.
fn unmap_caller_4k_unlock_all_rejected(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    pagetable: RwLockPageTableRoot, Ghost(held): Ghost<KernelK>, Tracked(cpu_perm): Tracked<LockPerm>, Tracked(thread_perm): Tracked<LockPerm>, Tracked(caller_perm): Tracked<LockPerm>,
    Tracked(pagetable_perm): Tracked<LockPerm>,
)
    requires
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k().inv(),
        held == (KernelK { cpu_arr: held.cpu_arr, cpu_op: held.cpu_op, thrd_mp: held.thrd_mp, ..old(steps).snapshot_k() }),
        held.thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), held.thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_perm),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, ..held }),
        old(krnl).thrd_mp.unchanged_except(&held.thrd_mp, caller_ptr),
        wlock_ensures(held.thrd_mp.spec_index(caller_ptr), old(krnl).thrd_mp.spec_index(caller_ptr), held.thrd_mp.lock_id_by_key(caller_ptr), old(lctx), caller_perm),
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).pt_mp.unchanged_except(&old(steps).snapshot_k().pt_mp, pagetable),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        ({
            let pre = old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view();
            let post = old(krnl).cpu_arr.spec_index(cpu_id).view();
            &&& !pre.locked()
            &&& post.locking_thread() == (RwLockState::Write { thread_id: old(lctx).thread_id(), lock_id: cpu_perm.lock_id() })
            &&& post.view().view() == pre.view().view()
            &&& post.being_killed() == pre.being_killed()
            &&& post.killer_info() == pre.killer_info()
            &&& cpu_perm.state() is WriteLock
            &&& cpu_perm.thread_id() == old(lctx).thread_id()
        }),
        old(steps).snapshot_k().pt_mp.spec_index(pagetable).inv(),
        !old(steps).snapshot_k().pt_mp.spec_index(pagetable).wlocked(),
        !old(steps).snapshot_k().pt_mp.spec_index(pagetable).locked_by_thread(old(lctx).thread_id()),
        old(krnl).pt_mp.spec_index(pagetable).locking_thread() == (RwLockState::Read {
            reader_map: (if old(steps).snapshot_k().pt_mp.spec_index(pagetable).locking_thread() is Read { old(steps).snapshot_k().pt_mp.spec_index(pagetable).locking_thread()->Read_reader_map } else { Map::empty() })
                .insert(old(lctx).thread_id(), pagetable_perm.lock_id()),
        }),
        old(krnl).pt_lower.view() =~= old(steps).snapshot_k().pt_lower.view().insert(pagetable, old(krnl).pt_lower.view().spec_index(pagetable)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.pagetable_window_locks == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pagetable).lower.pagetable_window_locks,
        pagetable_perm.state() is ReadLock,
        pagetable_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(pagetable).read_lock_perm_match(&pagetable_perm),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        thrd_ptr != caller_ptr,
        !old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_clean(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_clean(),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_clean(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        old(krnl).pt_mp.dom().contains(pagetable),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Read),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr, caller_ptr],
        old(lctx).pagetable_lock_map().dom() =~= set![pagetable],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view(),
{
    proof {
        if old(steps).snapshot_k().pt_mp.spec_index(pagetable).locking_thread() is Read {
            assert(old(steps).snapshot_k().pt_mp.spec_index(pagetable).locking_thread()->Read_reader_map.insert(lctx.thread_id(), pagetable_perm.lock_id()).remove(lctx.thread_id())
                =~= old(steps).snapshot_k().pt_mp.spec_index(pagetable).locking_thread()->Read_reader_map);
        }
    }
    krnl.runlock_pagetable(cpu_id, pagetable, Tracked(&mut *lctx), Tracked(pagetable_perm));
    krnl.wunlock_thread(caller_ptr, Tracked(&mut *lctx), Tracked(caller_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
    release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, Tracked(thread_perm), Tracked(cpu_perm));
    proof {
        assert_seqs_equal!(krnl.cpu_op.view().view(), old(steps).snapshot_k().cpu_op.view().view());
        kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), &*krnl);
    }
    proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
}

/// With cpu `cpu_id` and its running thread write-held since `held`, the thread's recorded caller `caller_ptr` write-held since, the
/// page table `pagetable` of the caller's process `prc_ptr` read-held since the entry snapshot `entry_lctx` was aligned with, the 2M
/// windows of `va_range` whose L3 entry links an L2 page held through `window_perms`, and every page of `va_range` mapped to RAM: records
/// the progress, enters the kernel step, unmaps the range, clears the progress, releases every lock, and records the exiting step.
fn unmap_caller_4k_unmap_and_finish(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, Ghost(va): Ghost<VAddr>, Ghost(range): Ghost<usize>,
    va_range: &VaRange4K, Ghost(thrd_prc): Ghost<RwLockProcessPtr>, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, Ghost(prc_ptr): Ghost<RwLockProcessPtr>,
    pagetable: RwLockPageTableRoot, cr3: PageTableRoot, pcid: Pcid, Ghost(entry_lctx): Ghost<LocalContext>, Ghost(held): Ghost<KernelK>, Tracked(cpu_perm): Tracked<LockPerm>,
    Tracked(thread_perm): Tracked<LockPerm>, Tracked(caller_perm): Tracked<LockPerm>, Tracked(pagetable_perm): Tracked<LockPerm>, Tracked(window_perms): Tracked<Map<WindowVa, LockPerm>>,
)
    requires
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).view().len() == 0,
        old(steps).snapshot_k().inv(),
        typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
        !(range == 0 || range > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range)),
        *va_range == spec_va_range_4k(va, range),
        va_range.wf(),
        held == (KernelK { cpu_arr: held.cpu_arr, cpu_op: held.cpu_op, thrd_mp: held.thrd_mp, ..old(steps).snapshot_k() }),
        held.cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        held.cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        held.thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), held.thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_perm),
        *old(krnl) == (KernelK { thrd_mp: old(krnl).thrd_mp, pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, ..held }),
        old(krnl).thrd_mp.unchanged_except(&held.thrd_mp, caller_ptr),
        wlock_ensures(held.thrd_mp.spec_index(caller_ptr), old(krnl).thrd_mp.spec_index(caller_ptr), held.thrd_mp.lock_id_by_key(caller_ptr), old(lctx), caller_perm),
        old(krnl).pt_mp.unchanged_except(&old(steps).snapshot_k().pt_mp, pagetable),
        old(krnl).pt_lower.view() =~= old(steps).snapshot_k().pt_lower.view().insert(pagetable, old(krnl).pt_lower.view().spec_index(pagetable)),
        ({
            let pre = old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view();
            let post = old(krnl).cpu_arr.spec_index(cpu_id).view();
            &&& !pre.locked()
            &&& post.locking_thread() == (RwLockState::Write { thread_id: old(lctx).thread_id(), lock_id: cpu_perm.lock_id() })
            &&& post.view().view() == pre.view().view()
            &&& post.view().kernel_call_perm() is None
            &&& post.being_killed() == pre.being_killed()
            &&& post.killer_info() == pre.killer_info()
            &&& cpu_perm.state() is WriteLock
            &&& cpu_perm.thread_id() == old(lctx).thread_id()
        }),
        !old(steps).snapshot_k().pt_mp.spec_index(pagetable).wlocked(),
        old(krnl).pt_mp.spec_index(pagetable).view() == old(steps).snapshot_k().pt_mp.spec_index(pagetable).view(),
        old(krnl).pt_mp.spec_index(pagetable).being_killed() == old(steps).snapshot_k().pt_mp.spec_index(pagetable).being_killed(),
        old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), pagetable_perm.lock_id()),
        old(krnl).pt_mp.spec_index(pagetable).locking_thread() == (RwLockState::Read {
            reader_map: (if old(steps).snapshot_k().pt_mp.spec_index(pagetable).locking_thread() is Read { old(steps).snapshot_k().pt_mp.spec_index(pagetable).locking_thread()->Read_reader_map } else { Map::empty() })
                .insert(old(lctx).thread_id(), pagetable_perm.lock_id()),
        }),
        pagetable_perm.state() is ReadLock,
        pagetable_perm.thread_id() == old(lctx).thread_id(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pagetable).mapping_4k(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pagetable).mapping_2m(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pagetable).mapping_1g(),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*va_range).contains(w)]
            va_range_2m_windows(*va_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            ==> window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger window_perms.dom().contains(w)]
            window_perms.dom().contains(w) ==> {
                &&& va_range_2m_windows(*va_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (pagetable, w), TypedLockMode::Write)
                &&& window_perms.index(w).state() is WriteLock
                &&& window_perms.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.l2_owner(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thread_id: window_perms.index(w).thread_id(), lock_id: window_perms.index(w).lock_id() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.l2_entry_hides_l1(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))] old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == pagetable && window_perms.dom().contains(w)),
        forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < va_range.len ==> {
            let w = window_of(va_range.view().spec_index(j));
            &&& window_perms.dom().contains(w)
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.l2_owner(
                whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thread_id: window_perms.index(w).thread_id(), lock_id: window_perms.index(w).lock_id() })
        },
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pagetable).lower.pagetable_window_locks, *va_range, cpu_id),
        pagetable_range_windows_unlocked(whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pagetable).lower.pagetable_window_locks, *va_range),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(thrd_prc),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).prc_mp.dom().contains(thrd_prc),
        !old(krnl).prc_mp.spec_index(thrd_prc).view().zombie,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pagetable == pagetable,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pagetable == pagetable,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == thrd_prc,
        old(krnl).ctn_mp.dom().contains(old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_clean(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        old(krnl).thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        !old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_container == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_proc == prc_ptr,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().proc_pagetable_ptr == pagetable,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_clean(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_clean(),
        prc_ptr != thrd_prc,
        old(krnl).pt_mp.dom().contains(pagetable),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.cr3 == cr3,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.kernel_l4_end <= spec_va2index(va).0,
        forall|j: int| #![trigger va_range.view().spec_index(j)] 0 <= j < va_range.len ==> {
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_4k().dom().contains(va_range.view().spec_index(j))
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_4k().spec_index(va_range.view().spec_index(j)).present
        },
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_mapping_4k_va_range_ram(va_range),
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Read),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr, caller_ptr],
        old(lctx).pagetable_lock_map().dom() =~= set![pagetable],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
        unmap_caller_4k_syscall_trace(final(steps).view(), cpu_id, va, range),
        RetValueType::Success == unmap_caller_4k_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range),
{
    broadcast use crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive;
    let ghost checked_table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
    proof {
        pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_perms_wf_at(krnl.pt_mp, pagetable); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
        krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::UnmapCaller4k { range: *va_range, unmapped: 0, flushed: false })), Tracked(&*lctx), Tracked(&thread_perm));
    proof {
        let entered_k = *krnl;
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        assert(unmap_caller_4k_trace_after_enter(steps.view(), cpu_id, *va_range)) by {
            unmap_caller_4k_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, caller_ptr, RetValueType::Success);
            kernel_cpu_thread_lock_states_changed_implies_u_step(&old(steps).snapshot_k(), &held, &entry_lctx, cpu_id, thrd_ptr, None);
            kernel_thread_and_pagetable_lock_modes_and_progress_changed_implies_u_step(&held, &entered_k, caller_ptr, prc_ptr, pagetable, thrd_ptr);
            unmap_caller_4k_enter_step_from_u(&old(steps).snapshot_k(), &held, &entered_k, cpu_id, thrd_ptr, thrd_prc, caller_ptr, prc_ptr, pagetable, va, range, *va_range);
            unmap_caller_4k_trace_enter_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(entered_k), cpu_id, *va_range);
        };
    }
    let ghost entered = steps.view();
    proof {
        assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).spec_mapping_4k_va_range_ram(va_range)) by { broadcast use spec_va_4k_valid_index_roundtrip, spec_index2va_2m_valid; };
    }
    unmap_caller_4k_range(krnl, va_range, pagetable, thrd_ptr, Ghost(caller_ptr), cpu_id, cr3, pcid, Ghost(checked_table), Tracked(&mut *lctx), Tracked(&mut *steps),
        Tracked(&cpu_perm), Tracked(&thread_perm), Tracked(&pagetable_perm), Tracked(&window_perms));
    proof {
        assert(unmap_caller_4k_trace_after_range(steps.view(), cpu_id, *va_range)) by { unmap_caller_4k_trace_range_steps(&*steps, entered, cpu_id, *va_range); };
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
    }
    unmap_caller_4k_release_and_exit(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Ghost(va), Ghost(range), va_range, thrd_ptr, caller_ptr, Ghost(prc_ptr), pagetable, Tracked(cpu_perm),
        Tracked(thread_perm), Tracked(caller_perm), Tracked(pagetable_perm), Tracked(window_perms));
    proof { unmap_caller_4k_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, caller_ptr, RetValueType::Success); }
}
} // verus!
