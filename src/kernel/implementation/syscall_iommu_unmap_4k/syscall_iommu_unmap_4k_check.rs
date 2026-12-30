// Module group: `syscall_iommu_unmap_4k_check`, `syscall_iommu_unmap_4k_exit`, `syscall_iommu_unmap_4k_range`, `syscall_iommu_unmap_4k_reject`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::syscall_iommu_unmap_4k_spec::*;
use super::syscall_iommu_unmap_4k_trace::*;

// ---- syscall_iommu_unmap_4k_check.rs ----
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

// ---- syscall_iommu_unmap_4k_exit.rs ----
verus! {
/// After the range is hidden, flushed and refunded: clear the progress, release the container first, then the IOMMU table, the
/// thread, the process, and the cpu, and record the exit step that completes the syscall trace.
#[inline(always)]
pub(super) fn iommu_unmap_4k_unlock_and_exit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, iova: VAddr, len: usize,
    ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, iommu_table: RwLockPageTableRoot, Tracked(iommu_table_perm): Tracked<LockPerm>,
    Tracked(thread_perm): Tracked<LockPerm>, Tracked(process_perm): Tracked<LockPerm>, Tracked(container_perm): Tracked<LockPerm>, Tracked(cpu_perm): Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_id() == cpu_id,
        old(steps).snapshot_k() == *old(krnl),
        old(lctx).lock_phase() is Acquire,
        len + 3 <= old(steps).view().len(),
        iommu_unmap_4k_partial_trace(old(steps).view(), cpu_id, spec_va_range_4k(iova, len)),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id] && old(lctx).container_lock_map().dom() =~= set![ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![prc_ptr] && old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).iommu_table_lock_map().dom() =~= set![iommu_table],
        old(lctx).pagetable_lock_map().dom().is_empty() && old(lctx).pagetable_window_lock_map().dom().is_empty() && old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty() && old(lctx).scheduler_lock_map().dom().is_empty() && old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty() && old(lctx).cpu_set_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty() && old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k) && old(lctx).holds_no_allocator_locks(PageSize::SZ2m) && old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
        cpu_perm.state() is WriteLock && cpu_perm.thread_id() == old(lctx).thread_id(),
        cpu_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        container_perm.state() is WriteLock && container_perm.thread_id() == old(lctx).thread_id(),
        container_perm.token() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id,
        process_perm.state() is WriteLock && process_perm.thread_id() == old(lctx).thread_id(),
        process_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        thread_perm.state() is WriteLock && thread_perm.thread_id() == old(lctx).thread_id(),
        thread_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_perm.state() is WriteLock && iommu_table_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_perm.token() == old(krnl).it_mp.spec_index(iommu_table).locking_thread()->Write_lock_id,
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is Write,
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).ctn_mp.dom().contains(ctn_ptr) && !old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() is Write,
        old(krnl).prc_mp.dom().contains(prc_ptr) && !old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie,
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table),
        old(krnl).thrd_mp.dom().contains(thrd_ptr) && !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr && old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty() && old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None && !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range: spec_va_range_4k(iova, len), unmapped: len, flushed: true }),
        old(krnl).it_mp.dom().contains(iommu_table) && old(krnl).it_mp.spec_index(iommu_table).view().leaves_present(),
        old(krnl).it_mp.spec_index(iommu_table).locking_thread() is Write,
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view()[0] == old(steps).view()[0],
        final(steps).view()[1] == old(steps).view()[1],
        final(steps).view().len() == old(steps).view().len() + 1,
        iommu_unmap_4k_syscall_trace(final(steps).view(), cpu_id, iova, len),
{
    let ghost exit_start = *krnl;
    proof { held_cpu_projected_writer(&*krnl, &*lctx, cpu_id); }
    let ghost exit_before = steps.view();
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(None), Tracked(&*lctx), Tracked(&thread_perm));
    proof {
        assert(!krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty()) by {
            process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
        };
    }
    krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_perm));
    krnl.wunlock_iommu_table(iommu_table, Tracked(&mut *lctx), Tracked(iommu_table_perm));
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_perm));
    krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
    proof {
        let exit_k = *krnl;
        steps.end_kernel_step_thread_syscall_progress_changed(&*krnl, &*lctx, thrd_ptr);
        cpu_op_wf_at(exit_start.cpu_op.view().view(), exit_start.cpu_arr, cpu_id);
        iommu_unmap_4k_exit_step_from_k(&exit_start, &exit_k, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, iommu_table);
        iommu_unmap_4k_trace_exit_step(exit_before, steps.view(), kernel_k_to_kernel_u(exit_start), kernel_k_to_kernel_u(exit_k), cpu_id, iova, len);
    }
}
} // verus!

// ---- syscall_iommu_unmap_4k_range.rs ----
verus! {
/// Hides every iova of `iova_range` in the write-held IOMMU table of the running thread's process, recording one leaf step
/// per iova and advancing the thread's progress to the whole range.
pub(super) fn iommu_unmap_4k_hide_range(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, iommu_table: RwLockPageTableRoot, iova_range: &VaRange4k, Tracked(iommu_table_perm): Tracked<&LockPerm>,
    Tracked(thread_perm): Tracked<&LockPerm>,
)
    requires
        old(lctx).cpu_id() == cpu_id, old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == *old(krnl),
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_id() == cpu_id,
        iova_range.wf(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
        thread_perm.state() is WriteLock,
        thread_perm.thread_id() == old(lctx).thread_id(),
        thread_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_perm.state() is WriteLock,
        iommu_table_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_perm.token() == old(krnl).it_mp.spec_index(iommu_table).locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is Write,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() is Write,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).locking_thread() is Write,
        old(krnl).prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table),
        old(krnl).it_mp.dom().contains(iommu_table),
        old(krnl).it_mp.spec_index(iommu_table).locking_thread() is Write,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range: *iova_range, unmapped: 0, flushed: false }),
        forall|j: int| #![trigger iova_range.view()[j]] 0 <= j < iova_range.len
            ==> old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova_range.view()[j]) && old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k()[iova_range.view()[j]].present,
        forall|v: VAddr| #![trigger old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v)]
            old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v) && !iova_range.view().contains(v) ==> old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k()[v].present,
        iommu_unmap_4k_partial_trace(old(steps).view(), cpu_id, *iova_range),
        2 <= old(steps).view().len(),
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_lock() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_lock(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).is_init() == old(krnl).ctn_mp.spec_index(ctn_ptr).is_init(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view() == old(krnl).ctn_mp.spec_index(ctn_ptr).view(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).control() == old(krnl).ctn_mp.spec_index(ctn_ptr).control(),
        final(krnl).prc_mp.dom().contains(prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range: *iova_range, unmapped: iova_range.len, flushed: false }),
        final(krnl).it_mp.dom().contains(iommu_table),
        final(krnl).it_mp.spec_index(iommu_table).locking_thread() == old(krnl).it_mp.spec_index(iommu_table).locking_thread(),
        forall|j: int| #![trigger iova_range.view()[j]] 0 <= j < iova_range.len
            ==> final(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova_range.view()[j]) && !final(krnl).it_mp.spec_index(iommu_table).view().mapping_4k()[iova_range.view()[j]].present,
        forall|v: VAddr| #![trigger final(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v)]
            final(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v) && !iova_range.view().contains(v) ==> final(krnl).it_mp.spec_index(iommu_table).view().mapping_4k()[v].present,
        iommu_unmap_4k_partial_trace(final(steps).view(), cpu_id, *iova_range),
        final(steps).view().len() == old(steps).view().len() + iova_range.len,
        final(steps).view()[0] == old(steps).view()[0],
        final(steps).view()[1] == old(steps).view()[1],
{
    let ghost r = *iova_range;
    let mut k = 0usize;
    while k < iova_range.len
        invariant
            krnl.inv(),
            typed_lock_maps_aligned(krnl, lctx),
            lctx.lock_phase() is Acquire,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            steps.snapshot_k() == *krnl,
            typed_lock_maps_unchanged(old(lctx), lctx),
            lctx.cpu_id() == cpu_id,
            lctx.thread_id() == old(lctx).thread_id(),
            index_valid(NUM_CPUS, cpu_id),
            0 <= k <= iova_range.len,
            r == *iova_range,
            r.wf(),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
            old(krnl).ctn_mp.dom().contains(ctn_ptr),
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            old(krnl).it_mp.dom().contains(iommu_table),
            2 <= old(steps).view().len(),
            thread_perm.state() is WriteLock,
            thread_perm.thread_id() == old(lctx).thread_id(),
            thread_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            iommu_table_perm.state() is WriteLock,
            iommu_table_perm.thread_id() == old(lctx).thread_id(),
            iommu_table_perm.token() == old(krnl).it_mp.spec_index(iommu_table).locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is Write,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
            old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() is Write,
            !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
            old(krnl).prc_mp.spec_index(prc_ptr).locking_thread() is Write,
            old(krnl).prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table),
            old(krnl).it_mp.spec_index(iommu_table).locking_thread() is Write,
            old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() is Write,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            krnl.cpu_op.view().view()[cpu_id as int] is InStep,
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            krnl.ctn_mp.dom().contains(ctn_ptr),
            krnl.ctn_mp.spec_index(ctn_ptr).view_lock() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_lock(),
            krnl.ctn_mp.spec_index(ctn_ptr).is_init() == old(krnl).ctn_mp.spec_index(ctn_ptr).is_init(),
            krnl.ctn_mp.spec_index(ctn_ptr).view() == old(krnl).ctn_mp.spec_index(ctn_ptr).view(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
            krnl.ctn_mp.spec_index(ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread(),
            krnl.ctn_mp.spec_index(ctn_ptr).control() == old(krnl).ctn_mp.spec_index(ctn_ptr).control(),
            krnl.prc_mp.dom().contains(prc_ptr),
            krnl.prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
            krnl.prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
            krnl.prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view(),
            krnl.prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
            krnl.prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
            krnl.prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
            krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::IommuUnmap4k { iova_range: r, unmapped: k, flushed: false }),
            krnl.it_mp.dom().contains(iommu_table),
            krnl.it_mp.spec_index(iommu_table).locking_thread() == old(krnl).it_mp.spec_index(iommu_table).locking_thread(),
            forall|j: int| #![trigger r.view()[j]] 0 <= j < r.len
                ==> krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(r.view()[j]) && krnl.it_mp.spec_index(iommu_table).view().mapping_4k()[r.view()[j]].present == (k <= j),
            forall|v: VAddr| #![trigger krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v)]
                krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v) && !r.view().contains(v) ==> krnl.it_mp.spec_index(iommu_table).view().mapping_4k()[v].present,

            iommu_unmap_4k_partial_trace(steps.view(), cpu_id, r),
            steps.view().len() == old(steps).view().len() + k,
            steps.view()[0] == old(steps).view()[0],
            steps.view()[1] == old(steps).view()[1],
        decreases iova_range.len - k,
    {
        let v = iova_range.index(k);
        let indices = va2index(v);
        proof { spec_va_4k_index_roundtrip_at(v, indices.0, indices.1, indices.2, indices.3); }
        let ghost leaf_pre = *krnl;
        proof { held_cpu_projected_writer(&*krnl, &*lctx, cpu_id); }
        krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::IommuUnmap4k { iova_range: r, unmapped: (k + 1) as usize, flushed: false })), Tracked(&*lctx), Tracked(thread_perm));
        let ghost leaf_mid = *krnl;
        clear_iommu_4k_mapping_present(krnl, iommu_table, indices, Tracked(&mut *lctx), Tracked(iommu_table_perm));
        proof {
            let leaf_post = *krnl;
            let before = steps.view();
            krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
            iommu_unmap_4k_leaf_step_from_k(&leaf_pre, &leaf_mid, &leaf_post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, iommu_table, r, k);
            iommu_unmap_4k_trace_middle_steps(before, steps.view(), cpu_id, r);
        }
        k = k + 1;
    }
}

/// Unmaps every hidden iova of `iova_range` from the write-held IOMMU table of the running thread's process, freeing each
/// page whose last mapping it was and crediting its 4K quota to the thread's pending counters `indirect` and `direct`.
pub(super) fn iommu_unmap_4k_reclaim_range(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, iommu_table: RwLockPageTableRoot, iova_range: &VaRange4k, indirect: &mut [usize; MAX_CONTAINER_TREE_DEPTH],
    direct: &mut usize, Tracked(iommu_table_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(steps).snapshot_k() == *old(krnl),
        old(lctx).page_lock_map().dom().is_empty(),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() == set![cpu_id],
        old(lctx).thread_lock_map().dom() == set![thrd_ptr],
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_id() == cpu_id,
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        iova_range.wf(),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
        thread_perm.state() is WriteLock,
        thread_perm.thread_id() == old(lctx).thread_id(),
        thread_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_perm.state() is WriteLock,
        iommu_table_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_perm.token() == old(krnl).it_mp.spec_index(iommu_table).locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table),
        old(krnl).it_mp.dom().contains(iommu_table),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        *old(direct) == old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
        forall|d: int| #![trigger old(indirect)[d]] 0 <= d < old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth
            ==> old(indirect)[d] == old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d),
        iommu_table_tlb_entries_present(old(krnl).iommu_tlb, old(krnl).irt.view(), old(krnl).it_mp, iommu_table),
        forall|v: VAddr| #![trigger old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v)]
            old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v) && !iova_range.view().contains(v) ==> old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k()[v].present,
        forall|j: int| #![trigger iova_range.view()[j]] 0 <= j < iova_range.len
            ==> old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova_range.view()[j]) && !old(krnl).it_mp.spec_index(iommu_table).view().mapping_4k()[iova_range.view()[j]].present,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view(),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_lock() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_lock(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).is_init() == old(krnl).ctn_mp.spec_index(ctn_ptr).is_init(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view() == old(krnl).ctn_mp.spec_index(ctn_ptr).view(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).control() == old(krnl).ctn_mp.spec_index(ctn_ptr).control(),
        final(krnl).prc_mp.dom().contains(prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            direct_free_quota_pending_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
            indirect_free_quota_pending_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view()
        }),
        *final(direct) == final(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
        forall|d: int| #![trigger final(indirect)[d]] 0 <= d < final(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth
            ==> final(indirect)[d] == final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d),
        final(krnl).it_mp.dom().contains(iommu_table),
        final(krnl).it_mp.spec_index(iommu_table).locking_thread() == old(krnl).it_mp.spec_index(iommu_table).locking_thread(),
        final(krnl).it_mp.spec_index(iommu_table).view().leaves_present(),
{
    let ghost r = *iova_range;
    let mut k = 0usize;
    while k < iova_range.len
        invariant
            krnl.inv(),
            typed_lock_maps_aligned(krnl, lctx),
            lctx.lock_phase() is Acquire,
            steps.snapshot_k() == *krnl,
            steps.view() == old(steps).view(),
            typed_lock_maps_unchanged(old(lctx), lctx),
            lctx.cpu_id() == cpu_id,
            lctx.thread_id() == old(lctx).thread_id(),
            old(lctx).page_lock_map().dom().is_empty(),
            held_locks_order_below(krnl, lctx, ALLOCATOR_CACHE_4K_MAJOR),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() == set![cpu_id],
            old(lctx).thread_lock_map().dom() == set![thrd_ptr],
            index_valid(NUM_CPUS, cpu_id),
            0 <= k <= iova_range.len,
            r == *iova_range,
            r.wf(),
            typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
            thread_perm.state() is WriteLock,
            thread_perm.thread_id() == old(lctx).thread_id(),
            thread_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            iommu_table_perm.state() is WriteLock,
            iommu_table_perm.thread_id() == old(lctx).thread_id(),
            iommu_table_perm.token() == old(krnl).it_mp.spec_index(iommu_table).locking_thread()->Write_lock_id,
            old(krnl).prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            krnl.cpu_op.view().view()[cpu_id as int] is InStep,
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            krnl.ctn_mp.dom().contains(ctn_ptr),
            krnl.ctn_mp.spec_index(ctn_ptr).view_lock() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_lock(),
            krnl.ctn_mp.spec_index(ctn_ptr).is_init() == old(krnl).ctn_mp.spec_index(ctn_ptr).is_init(),
            krnl.ctn_mp.spec_index(ctn_ptr).view() == old(krnl).ctn_mp.spec_index(ctn_ptr).view(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
            krnl.ctn_mp.spec_index(ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread(),
            krnl.ctn_mp.spec_index(ctn_ptr).control() == old(krnl).ctn_mp.spec_index(ctn_ptr).control(),
            krnl.prc_mp.dom().contains(prc_ptr),
            krnl.prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
            krnl.prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
            krnl.prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view(),
            krnl.prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
            krnl.prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
            krnl.prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            !thread_is_dangling(krnl.thrd_mp.spec_index(thrd_ptr)),
            krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
                direct_free_quota_pending_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
                indirect_free_quota_pending_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view()
            }),
            *direct == krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
            forall|d: int| #![trigger indirect[d]] 0 <= d < krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth
                ==> indirect[d] == krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d),
            krnl.it_mp.dom().contains(iommu_table),
            krnl.it_mp.spec_index(iommu_table).locking_thread() == old(krnl).it_mp.spec_index(iommu_table).locking_thread(),
            iommu_table_tlb_entries_present(krnl.iommu_tlb, krnl.irt.view(), krnl.it_mp, iommu_table),
            forall|v: VAddr| #![trigger krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v)]
                krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(v) && !r.view().contains(v) ==> krnl.it_mp.spec_index(iommu_table).view().mapping_4k()[v].present,

            forall|j: int| #![trigger r.view()[j]] 0 <= j < r.len
                ==> krnl.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(r.view()[j]) == (k <= j) && (k <= j ==> !krnl.it_mp.spec_index(iommu_table).view().mapping_4k()[r.view()[j]].present),
        decreases iova_range.len - k,
    {
        let v = iova_range.index(k);
        let indices = va2index(v);
        proof { spec_va_4k_index_roundtrip_at(v, indices.0, indices.1, indices.2, indices.3); }
        reclaim_unmapped_iommu_4k_page(krnl, iommu_table, indices, thrd_ptr, cpu_id, indirect, direct, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(iommu_table_perm),
            Tracked(thread_perm));
        k = k + 1;
    }
}
} // verus!

// ---- syscall_iommu_unmap_4k_reject.rs ----
verus! {
/// With cpu `cpu_id` and its running thread's container held since the snapshot, the second section's start, and the process
/// and thread write-locked since, and nothing else held: releases the container first, then the thread, the process, and the
/// cpu, and records the release step from the snapshot.
pub(super) fn iommu_unmap_4k_unlock_thread_rejected(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, Tracked(cpu_perm): Tracked<LockPerm>, Tracked(container_perm): Tracked<LockPerm>,
    Tracked(process_perm): Tracked<LockPerm>, Tracked(thread_perm): Tracked<LockPerm>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(steps).snapshot_k().inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        *old(krnl) == (KernelK { prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
        old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, prc_ptr),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_perm.token() }),
        cpu_perm.state() is WriteLock && cpu_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: container_perm.token() }),
        old(krnl).ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
        container_perm.state() is WriteLock && container_perm.thread_id() == old(lctx).thread_id(),
        wlock_ensures(old(steps).snapshot_k().prc_mp.spec_index(prc_ptr), old(krnl).prc_mp.spec_index(prc_ptr), old(steps).snapshot_k().prc_mp.lock_id_by_key(prc_ptr), old(lctx), process_perm),
        wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), old(krnl).thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_perm),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).ctn_mp.dom().contains(ctn_ptr) && !old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        old(krnl).prc_mp.dom().contains(prc_ptr) && !old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        old(krnl).thrd_mp.dom().contains(thrd_ptr) && !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty() && old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id] && old(lctx).container_lock_map().dom() =~= set![ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![prc_ptr] && old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).pagetable_lock_map().dom().is_empty() && old(lctx).iommu_table_lock_map().dom().is_empty() && old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).page_lock_map().dom().is_empty() && old(lctx).endpoint_lock_map().dom().is_empty() && old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty() && old(lctx).cpu_set_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty() && old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k) && old(lctx).holds_no_allocator_locks(PageSize::SZ2m) && old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
        container_release_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
        container_release_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id),
{
    krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_perm));
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_perm));
    krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
    }
}

/// With cpu `cpu_id` and its running thread's container held since the snapshot, the second section's start, and the process,
/// the thread, and the process's IOMMU table `iommu_table` write-locked since, and nothing else held: releases the container
/// first, then the IOMMU table, the thread, the process, and the cpu, and records the release step from the snapshot.
pub(super) fn iommu_unmap_4k_unlock_rejected(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, iommu_table: RwLockPageTableRoot, Tracked(cpu_perm): Tracked<LockPerm>,
    Tracked(container_perm): Tracked<LockPerm>, Tracked(process_perm): Tracked<LockPerm>, Tracked(thread_perm): Tracked<LockPerm>, Tracked(iommu_table_perm): Tracked<LockPerm>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(steps).snapshot_k().inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        *old(krnl) == (KernelK { prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, it_mp: old(krnl).it_mp, ..old(steps).snapshot_k() }),
        old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, prc_ptr),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        old(krnl).it_mp.unchanged_except(&old(steps).snapshot_k().it_mp, iommu_table),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_perm.token() }),
        cpu_perm.state() is WriteLock && cpu_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: container_perm.token() }),
        old(krnl).ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
        container_perm.state() is WriteLock && container_perm.thread_id() == old(lctx).thread_id(),
        wlock_ensures(old(steps).snapshot_k().prc_mp.spec_index(prc_ptr), old(krnl).prc_mp.spec_index(prc_ptr), old(steps).snapshot_k().prc_mp.lock_id_by_key(prc_ptr), old(lctx), process_perm),
        wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), old(krnl).thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_perm),
        wlock_ensures(old(steps).snapshot_k().it_mp.spec_index(iommu_table), old(krnl).it_mp.spec_index(iommu_table), old(steps).snapshot_k().it_mp.lock_id_by_key(iommu_table), old(lctx), iommu_table_perm),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).ctn_mp.dom().contains(ctn_ptr) && !old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        old(krnl).prc_mp.dom().contains(prc_ptr) && !old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        old(krnl).thrd_mp.dom().contains(thrd_ptr) && !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty() && old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).it_mp.dom().contains(iommu_table) && old(krnl).it_mp.spec_index(iommu_table).view().leaves_present(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id] && old(lctx).container_lock_map().dom() =~= set![ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![prc_ptr] && old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).iommu_table_lock_map().dom() =~= set![iommu_table],
        old(lctx).pagetable_lock_map().dom().is_empty() && old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).page_lock_map().dom().is_empty() && old(lctx).endpoint_lock_map().dom().is_empty() && old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty() && old(lctx).cpu_set_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty() && old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k) && old(lctx).holds_no_allocator_locks(PageSize::SZ2m) && old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
        container_release_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
        container_release_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id),
{
    krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_perm));
    krnl.wunlock_iommu_table(iommu_table, Tracked(&mut *lctx), Tracked(iommu_table_perm));
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_perm));
    krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
    }
}
} // verus!
