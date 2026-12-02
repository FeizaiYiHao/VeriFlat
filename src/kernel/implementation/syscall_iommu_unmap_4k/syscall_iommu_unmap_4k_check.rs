use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{other_threads_holdings_kept, kernel_invariant_implies_other_threads_holdings_kept_reflexive};
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept;
use super::syscall_iommu_unmap_4k_spec::*;
use super::syscall_iommu_unmap_4k_trace::*;
use super::syscall_iommu_unmap_4k_reject::{iommu_unmap_4k_unlock_rejected, iommu_unmap_4k_unlock_thread_rejected};

verus! {
/// Validates the arguments, write-locks cpu `cpu_id`, its running thread's container, process, and thread, and the process's
/// IOMMU table, and checks that every iova of the range is a present user 4K leaf of it. A rejected call releases every lock,
/// records no step, and returns `iommu_unmap_4k_syscall_result` of the entry state; otherwise the five locks are held, nothing
/// else changed, and the result is Success.
pub(super) fn iommu_unmap_4k_lock_and_check(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, iova: VAddr, range: usize)
    -> (ret: Result<(Unmap4kLocked, RwLockPageTableRoot, Tracked<LockPerm>), RetValueType>)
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
        ret is Err ==> other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ret is Err ==> ({
            &&& ret->Err_0 == iommu_unmap_4k_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, iova, range)
            &&& !(ret->Err_0 is Success)
            &&& final(lctx).kernel_view_locking_state() is Release
            &&& final(lctx).no_locks_held()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(steps).view().len() == 0
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0.0;
            let iommu_table = ret->Ok_0.1;
            let iommu_table_perm = ret->Ok_0.2.view();
            let iova_range = spec_va_range_4k(iova, range);
            let table = final(krnl).it_mp.spec_index(iommu_table);
            let thread = final(krnl).thrd_mp.spec_index(e.thread_ptr);
            &&& RetValueType::Success == iommu_unmap_4k_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, iova, range)
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(steps).view().len() == 1
            &&& final(steps).view()[0].old_u == kernel_k_to_kernel_u(*old(krnl))
            &&& iommu_unmap_4k_partial_trace(final(steps).view(), cpu_id, iova_range)
            &&& final(lctx).kernel_view_locking_state() is Acquire
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= set![e.container_ptr]
            &&& final(lctx).process_lock_map().dom() =~= set![e.process_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.thread_ptr]
            &&& final(lctx).iommu_table_lock_map().dom() =~= set![iommu_table]
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).endpoint_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
            &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
            &&& final(lctx).cpu_set_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_lock_map().dom().is_empty()
            &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_window_lock_map().dom().is_empty()
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ2m)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& final(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).container_lock_map(), e.container_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.process_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.thread_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).iommu_table_lock_map(), iommu_table, TypedLockMode::Write)
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).view().iommu_table == Some(iommu_table)
            &&& final(krnl).it_mp.dom().contains(iommu_table)
            &&& table.view().leaves_present()
            &&& final(krnl).ctn_mp.dom().contains(e.container_ptr) && final(krnl).prc_mp.dom().contains(e.process_ptr) && final(krnl).thrd_mp.dom().contains(e.thread_ptr)
            &&& iommu_table_perm.state() is WriteLock
            &&& iommu_table_perm.thread_id() == final(lctx).thread_id()
            &&& iommu_table_perm.lock_id() == table.locking_thread()->Write_lock_id
            &&& forall|j: int| #![trigger iova_range.view()[j]] 0 <= j < range
                ==> table.view().mapping_4k().dom().contains(iova_range.view()[j]) && table.view().mapping_4k()[iova_range.view()[j]].present
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(e.process_ptr)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(e.thread_ptr)
            &&& thread.view().owning_proc == e.process_ptr
            &&& thread.view().owning_container == e.container_ptr
            &&& thread.view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped: 0, flushed: false })
            &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thread_id: final(lctx).thread_id(), lock_id: e.cpu_lock_perm.view().lock_id() })
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None
            &&& !old(krnl).ctn_mp.spec_index(e.container_ptr).locked()
            &&& final(krnl).ctn_mp.spec_index(e.container_ptr).locking_thread() == (RwLockState::Write { thread_id: final(lctx).thread_id(), lock_id: e.container_lock_perm.view().lock_id() })
            &&& final(krnl).ctn_mp.spec_index(e.container_ptr).lock_process_owner_u() == Some(LockOwnerId::Some(final(krnl).prc_mp.spec_index(e.process_ptr).view_rodata().view().depth))
            &&& final(krnl).ctn_mp.spec_index(e.container_ptr).view() == old(krnl).ctn_mp.spec_index(e.container_ptr).view()
            &&& final(krnl).ctn_mp.spec_index(e.container_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(e.container_ptr).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(e.container_ptr).being_killed() == old(krnl).ctn_mp.spec_index(e.container_ptr).being_killed()
            &&& e.container_lock_perm.view().state() is WriteLock
            &&& e.container_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).locking_thread() == (RwLockState::Write { thread_id: final(lctx).thread_id(), lock_id: e.process_lock_perm.view().lock_id() })
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).view() == old(krnl).prc_mp.spec_index(e.process_ptr).view()
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).view_rodata() == old(krnl).prc_mp.spec_index(e.process_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).control() == old(krnl).prc_mp.spec_index(e.process_ptr).control()
            &&& !old(krnl).prc_mp.spec_index(e.process_ptr).locked()
            &&& e.process_lock_perm.view().state() is WriteLock
            &&& e.process_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.process_lock_perm.view().ordering_lock_id() == old(krnl).prc_mp.lock_id_by_key(e.process_ptr)
            &&& wlock_ensures(old(krnl).it_mp.spec_index(iommu_table), table, old(krnl).it_mp.lock_id_by_key(iommu_table), final(lctx), iommu_table_perm)
            &&& thread.locking_thread() == (RwLockState::Write { thread_id: final(lctx).thread_id(), lock_id: e.thread_lock_perm.view().lock_id() })
            &&& e.thread_lock_perm.view().state() is WriteLock
            &&& e.thread_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().free_quota_pending_clean()
            &&& thread.view().temp_alloc_clean()
            &&& !thread.view().exited.view()
            &&& !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& !final(krnl).ctn_mp.spec_index(e.container_ptr).being_killed() && !final(krnl).ctn_mp.spec_index(e.container_ptr).view().zombie
            &&& !final(krnl).ctn_mp.spec_index(e.container_ptr).view_ghost().owned_processes.view().is_empty()
            &&& !final(krnl).prc_mp.spec_index(e.process_ptr).being_killed() && final(krnl).prc_mp.spec_index(e.process_ptr).view().state.view() is Running
            &&& !thread.being_killed()
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)
            &&& !final(krnl).prc_mp.spec_index(e.process_ptr).view().zombie
        }),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if range == 0 || range > usize::MAX / 4096usize || !va_4k_valid(iova) {
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { kernel_invariant_implies_other_threads_holdings_kept_reflexive(*krnl, lctx.thread_id()); };
            steps.end_kernel_step_unchanged(&*krnl, &*lctx);
        }
        return Err(RetValueType::Error);
    }
    let span = range * 4096usize;
    if iova >= usize::MAX - span || !va_4k_range_valid(iova, range) {
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { kernel_invariant_implies_other_threads_holdings_kept_reflexive(*krnl, lctx.thread_id()); };
            steps.end_kernel_step_unchanged(&*krnl, &*lctx);
        }
        return Err(RetValueType::Error);
    }
    let locked = match unmap_4k_lock_running_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id) {
        Ok(e) => e,
        Err(r) => {
            proof { iommu_unmap_4k_result_from_k(&*old(krnl), cpu_id, iova, range, r); }
            return Err(r);
        },
    };
    let Tracked(cpu_perm) = locked.cpu_lock_perm;
    let Tracked(container_perm) = locked.container_lock_perm;
    let Tracked(process_perm) = locked.process_lock_perm;
    let Tracked(thread_perm) = locked.thread_lock_perm;
    let (ctn_ptr, prc_ptr, thrd_ptr) = (locked.container_ptr, locked.process_ptr, locked.thread_ptr);
    proof { process_perms_wf_implies_map_perms_wf(krnl.prc_mp); }
    let iommu_table_opt = krnl.prc_mp.borrow_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(&process_perm)).iommu_table;
    proof { process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, prc_ptr); }
    if iommu_table_opt.is_none() {
        assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        iommu_unmap_4k_unlock_thread_rejected(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, Tracked(cpu_perm), Tracked(container_perm),
            Tracked(process_perm), Tracked(thread_perm));
        proof { iommu_unmap_4k_result_from_k(&*old(krnl), cpu_id, iova, range, RetValueType::ErrorPciNoIommuTable); }
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        return Err(RetValueType::ErrorPciNoIommuTable);
    }
    let iommu_table = iommu_table_opt.unwrap();
    let Tracked(iommu_table_perm) = krnl.wlock_iommu_table(iommu_table, Tracked(&mut *lctx));
    let iova_range = VaRange4K::new(iova, range);
    proof {
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp); iommu_table_perms_wf_at(krnl.it_mp, iommu_table);
        assert(iova_range == spec_va_range_4k(iova, range)) by { iova_range.wf_implies_view_index_is_start_plus_offset(); };
    }
    let present = va2index(iova).0 >= krnl.dflt_pt.borrow().kernel_l4_end && {
        let it = krnl.it_mp.borrow_typed(iommu_table, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), Tracked(&iommu_table_perm));
        it.mapping_4k_va_range_present(&iova_range)
    };
    if !present {
        assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        iommu_unmap_4k_unlock_rejected(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, iommu_table, Tracked(cpu_perm),
            Tracked(container_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(iommu_table_perm));
        proof { iommu_unmap_4k_result_from_k(&*old(krnl), cpu_id, iova, range, RetValueType::ErrorIommuIovaNotMapped); }
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        return Err(RetValueType::ErrorIommuIovaNotMapped);
    }
    proof { iommu_unmap_4k_result_from_k(&*old(krnl), cpu_id, iova, range, RetValueType::Success); }
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::IommuUnmap4k { iova_range: spec_va_range_4k(iova, range), unmapped: 0, flushed: false })), Tracked(&*lctx),
        Tracked(&thread_perm));
    proof {
        let entered_k = *krnl;
        let before = steps.view();
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        iommu_unmap_4k_enter_step_from_k(&*old(krnl), &entered_k, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, iommu_table, iova, range, &*krnl);
        iommu_unmap_4k_trace_enter_step(before, steps.view(), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(entered_k), cpu_id, spec_va_range_4k(iova, range));
    }
    Ok((Unmap4kLocked {
        container_ptr: ctn_ptr, process_ptr: prc_ptr, thread_ptr: thrd_ptr, cpu_lock_perm: Tracked(cpu_perm), container_lock_perm: Tracked(container_perm), process_lock_perm: Tracked(process_perm),
        thread_lock_perm: Tracked(thread_perm),
    }, iommu_table, Tracked(iommu_table_perm)))
}
} // verus!
