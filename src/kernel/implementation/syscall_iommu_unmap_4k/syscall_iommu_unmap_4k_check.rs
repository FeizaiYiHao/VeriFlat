use vstd::prelude::*;
use crate::*;
use super::syscall_iommu_unmap_4k_spec::*;
use super::syscall_iommu_unmap_4k_trace::*;
use super::syscall_iommu_unmap_4k_reject::{iommu_unmap_4k_unlock_rejected, iommu_unmap_4k_unlock_thread_rejected};

verus! {
/// Validates the arguments, write-locks cpu `cpu_id` and its running thread's container and records the container lock step,
/// then write-locks the process, the thread, and the process's IOMMU table, and checks that every iova of the range is a present
/// user 4K leaf of it. A call rejected before the container lock records no step; one rejected after it releases the container
/// first and records the release step. Either returns `iommu_unmap_4k_syscall_result` over the entry state and the state the
/// second section started from. Otherwise the five locks are held, the enter step is recorded after the lock step, and the
/// result is Success.
pub(super) fn iommu_unmap_4k_lock_and_check(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, iova: VAddr, range: usize)
    -> (ret: Result<(Unmap4kLocked, RwLockPageTableRoot, Tracked<LockPerm>), RetValueType>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).view().len() == 0,
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ret is Err ==> ({
            let r = ret->Err_0;
            let pre = kernel_k_to_kernel_u(*old(krnl));
            let trace = final(steps).view();
            let before_lock = r is Error || r is CpuIdle || r is ErrorContainerKilled || r is ErrorContainerLockOrderConflict;
            &&& r == iommu_unmap_4k_syscall_result(pre, second_section_state(trace, pre), cpu_id, iova, range)
            &&& !(r is Success)
            &&& final(lctx).lock_phase() is Release
            &&& final(lctx).no_locks_held()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& before_lock ==> trace.len() == 0
            &&& !before_lock ==> iommu_unmap_4k_rejected_trace(trace, pre, cpu_id)
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0.0;
            let iommu_table = ret->Ok_0.1;
            let iommu_table_perm = ret->Ok_0.2.view();
            let iova_range = spec_va_range_4k(iova, range);
            let table = final(krnl).it_mp.spec_index(iommu_table);
            let thread = final(krnl).thrd_mp.spec_index(e.thrd_ptr);
            &&& RetValueType::Success == iommu_unmap_4k_syscall_result(kernel_k_to_kernel_u(*old(krnl)), final(steps).view()[1].old_u, cpu_id, iova, range)
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(steps).view().len() == 2
            &&& final(steps).view()[0].old_u == kernel_k_to_kernel_u(*old(krnl))
            &&& iommu_unmap_4k_partial_trace(final(steps).view(), cpu_id, iova_range)
            &&& final(lctx).lock_phase() is Acquire
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= set![e.ctn_ptr]
            &&& final(lctx).process_lock_map().dom() =~= set![e.prc_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.thrd_ptr]
            &&& final(lctx).iommu_table_lock_map().dom() =~= set![iommu_table]
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).endpoint_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
            &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
            &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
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
            &&& typed_lock_map_contains_mode(final(lctx).container_lock_map(), e.ctn_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.prc_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.thrd_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).iommu_table_lock_map(), iommu_table, TypedLockMode::Write)
            &&& final(krnl).prc_mp.spec_index(e.prc_ptr).view().it_ptr == Some(iommu_table)
            &&& final(krnl).it_mp.dom().contains(iommu_table)
            &&& table.view().leaves_present()
            &&& final(krnl).ctn_mp.dom().contains(e.ctn_ptr) && final(krnl).prc_mp.dom().contains(e.prc_ptr) && final(krnl).thrd_mp.dom().contains(e.thrd_ptr)
            &&& iommu_table_perm.state() is WriteLock
            &&& iommu_table_perm.thread_id() == final(lctx).thread_id()
            &&& iommu_table_perm.token() == table.locking_thread()->Write_lock_id
            &&& forall|j: int| #![trigger iova_range.view()[j]] 0 <= j < range
                ==> table.view().mapping_4k().dom().contains(iova_range.view()[j]) && table.view().mapping_4k()[iova_range.view()[j]].present
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(e.prc_ptr)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(e.thrd_ptr)
            &&& thread.view().owning_prc == e.prc_ptr
            &&& thread.view().owning_ctn == e.ctn_ptr
            &&& thread.view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range, unmapped: 0, flushed: false })
            &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: e.cpu_lock_perm.view().token() })
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None
            &&& final(krnl).ctn_mp.spec_index(e.ctn_ptr).locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: e.ctn_lock_perm.view().token() })
            &&& final(krnl).ctn_mp.spec_index(e.ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(final(krnl).prc_mp.spec_index(e.prc_ptr).view_rodata().view().depth))
            &&& e.ctn_lock_perm.view().state() is WriteLock
            &&& e.ctn_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& final(krnl).prc_mp.spec_index(e.prc_ptr).locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: e.prc_lock_perm.view().token() })
            &&& e.prc_lock_perm.view().state() is WriteLock
            &&& e.prc_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& table.locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: iommu_table_perm.token() })
            &&& thread.locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: e.thrd_lock_perm.view().token() })
            &&& e.thrd_lock_perm.view().state() is WriteLock
            &&& e.thrd_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& thread.view().free_quota_pending_empty()
            &&& thread.view().temp_alloc_empty()
            &&& thread.view().reserved_pcid.view() is None
            &&& !thread.view().exited.view()
            &&& !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& !final(krnl).ctn_mp.spec_index(e.ctn_ptr).being_killed() && !final(krnl).ctn_mp.spec_index(e.ctn_ptr).view().zombie
            &&& !final(krnl).ctn_mp.spec_index(e.ctn_ptr).view_ghost().owned_prcs.view().is_empty()
            &&& !final(krnl).prc_mp.spec_index(e.prc_ptr).being_killed() && final(krnl).prc_mp.spec_index(e.prc_ptr).view().state.view() is Running
            &&& !thread.being_killed()
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)
            &&& !final(krnl).prc_mp.spec_index(e.prc_ptr).view().zombie
        }),
{
    hide(Set::is_empty);
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if range == 0 || range > usize::MAX / 4096usize || !va_4k_valid(iova) {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_unchanged(&*krnl, &*lctx); }
        return Err(RetValueType::Error);
    }
    let span = range * 4096usize;
    if iova >= usize::MAX - span || !va_4k_range_valid(iova, range) {
        proof { enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_unchanged(&*krnl, &*lctx); }
        return Err(RetValueType::Error);
    }
    let (locked_res, Ghost(mid)) = unmap_4k_lock_running_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    let locked = match locked_res {
        Ok(e) => e,
        Err(r) => {
            proof {
                iommu_unmap_4k_result_from_k(&*old(krnl), &mid, cpu_id, iova, range, r);
                if !(r is CpuIdle || r is ErrorContainerKilled || r is ErrorContainerLockOrderConflict) {
                    iommu_unmap_4k_trace_rejected(steps.view(), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(mid), cpu_id);
                }
            }
            return Err(r);
        },
    };
    let Tracked(cpu_perm) = locked.cpu_lock_perm;
    let Tracked(container_perm) = locked.ctn_lock_perm;
    let Tracked(process_perm) = locked.prc_lock_perm;
    let Tracked(thread_perm) = locked.thrd_lock_perm;
    let (ctn_ptr, prc_ptr, thrd_ptr) = (locked.ctn_ptr, locked.prc_ptr, locked.thrd_ptr);
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); }
    let iommu_table_opt = krnl.prc_mp.borrow_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(&process_perm)).it_ptr;
    proof { process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, prc_ptr); }
    if iommu_table_opt.is_none() {
        iommu_unmap_4k_unlock_thread_rejected(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, Tracked(cpu_perm), Tracked(container_perm),
            Tracked(process_perm), Tracked(thread_perm));
        proof {
            iommu_unmap_4k_result_from_k(&*old(krnl), &mid, cpu_id, iova, range, RetValueType::ErrorPciNoIommuTable);
            iommu_unmap_4k_trace_rejected(steps.view(), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(mid), cpu_id);
        }
        return Err(RetValueType::ErrorPciNoIommuTable);
    }
    let iommu_table = iommu_table_opt.unwrap();
    let Tracked(iommu_table_perm) = krnl.wlock_iommu_table(iommu_table, Tracked(&mut *lctx));
    let iova_range = VaRange4k::new(iova, range);
    proof {
        iommu_table_objects_wf_implies_map_perms_wf(krnl.it_mp);
        assert(iova_range == spec_va_range_4k(iova, range)) by { iova_range.wf_implies_view_index_is_start_plus_offset(); };
    }
    let present = va2index(iova).0 >= krnl.dflt_pt.borrow().kernel_l4_end && {
        let it = krnl.it_mp.borrow_typed(iommu_table, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), Tracked(&iommu_table_perm));
        it.mapping_4k_va_range_present(&iova_range)
    };
    if !present {
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }
        iommu_unmap_4k_unlock_rejected(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, iommu_table, Tracked(cpu_perm),
            Tracked(container_perm), Tracked(process_perm), Tracked(thread_perm), Tracked(iommu_table_perm));
        proof {
            iommu_unmap_4k_result_from_k(&*old(krnl), &mid, cpu_id, iova, range, RetValueType::ErrorIommuIovaNotMapped);
            iommu_unmap_4k_trace_rejected(steps.view(), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(mid), cpu_id);
        }
        return Err(RetValueType::ErrorIommuIovaNotMapped);
    }
    proof { iommu_unmap_4k_result_from_k(&*old(krnl), &mid, cpu_id, iova, range, RetValueType::Success); }
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::IommuUnmap4k { iova_range: spec_va_range_4k(iova, range), unmapped: 0, flushed: false })), Tracked(&*lctx),
        Tracked(&thread_perm));
    proof {
        let entered_k = *krnl;
        let before = steps.view();
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        iommu_unmap_4k_enter_step_from_k(&*old(krnl), &mid, &entered_k, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, iommu_table, iova, range, &*krnl);
        iommu_unmap_4k_trace_enter_step(before, steps.view(), kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(entered_k), cpu_id, spec_va_range_4k(iova, range));
    }
    Ok((Unmap4kLocked {
        ctn_ptr, prc_ptr, thrd_ptr, cpu_lock_perm: Tracked(cpu_perm), ctn_lock_perm: Tracked(container_perm), prc_lock_perm: Tracked(process_perm),
        thrd_lock_perm: Tracked(thread_perm),
    }, iommu_table, Tracked(iommu_table_perm)))
}
} // verus!
