use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept, kernel_invariant_implies_other_threads_holdings_kept_reflexive};
use super::syscall_new_container::NewContainerOwnersLocked;
use super::syscall_new_container_spec::*;
use super::syscall_new_container_trace::*;

verus! {
/// Takes the cpu and container locks of `new_container_lock_owners` and locks the caller's process and thread, rejecting
/// every failing check with all locks released and a stutter trace from the entry snapshot; otherwise returns the four
/// locks held with the caller's quota and endpoint slot checked.
pub(super) fn new_container_lock_process_and_thread(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    va: usize, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, ep_idx: Option<EndpointIdx>,
    initial_regs: &Registers, source_range: VaRange4K, parent_ctn_ptr: RwLockContainerPtr, parent_prc_ptr: RwLockProcessPtr,
    current_thrd_ptr: RwLockThreadPtr, parent_cpu_set: RwLockCpuSetPtr, Tracked(cpu_lock_perm): Tracked<LockPerm>,
    Tracked(container_lock_perm): Tracked<LockPerm>,
) -> (ret: Result<NewContainerOwnersLocked, RetValueType>)
    requires
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        index_valid(NUM_CPUS, cpu_id),
        ep_idx is Some ==> edp_idx_valid(ep_idx->Some_0),
        cpu_id == old(lctx).cpu_id(),
        old(steps).snapshot_k().inv(),
        source_range == spec_va_range_4k(va, range),
        source_range.wf(),
        0 < range <= (usize::MAX - 9) / 3 && range <= usize::MAX / 4096 && va_4k_valid(va) && index_valid(NUM_CPUS, transfer_cpu_id),
        va < usize::MAX - range * 4096 && va_4k_range_valid(va, range),
        process_quota_4k <= funding_page_count && funding_page_count <= usize::MAX - 9 - 3 * range,
        old(krnl).inv(),
        old(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, ..old(steps).snapshot_k() }),
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).ctn_mp.unchanged_except(&old(steps).snapshot_k().ctn_mp, parent_ctn_ptr),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).locking_thread() is None,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).value.killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.killer_info(),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view() == old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).view(),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata() == old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).view_rodata(),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_ghost() == old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).view_ghost(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(current_thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container == parent_ctn_ptr,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(parent_prc_ptr),
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() && !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(lctx).page_lock_map().dom().is_empty() && old(lctx).endpoint_lock_map().dom().is_empty() && old(lctx).pagetable_lock_map().dom().is_empty() && old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty() && old(lctx).pcid_allocator_lock_map().dom().is_empty() && old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty() && old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty() && old(lctx).process_lock_map().dom().is_empty() && old(lctx).thread_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k) && old(lctx).holds_no_allocator_locks(PageSize::SZ2m) && old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr],
        old(lctx).container_lock_map().index(parent_ctn_ptr).lock_id == dynamic_container_lock_id(parent_ctn_ptr, old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth,
            LockOwnerId::Some(old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth)),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed() && !old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().zombie,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).lock_process_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth)),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().container_depth,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().cpu_set == parent_cpu_set,
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_ghost().owned_processes.view().is_empty(),
        container_lock_perm.state() is WriteLock && container_lock_perm.thread_id() == old(lctx).thread_id(),
        container_lock_perm.lock_id() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(parent_prc_ptr),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().owning_container == parent_ctn_ptr,
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().process_depth,
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().container_depth == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_container == parent_ctn_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_proc == parent_prc_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().container_depth == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().container_depth,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().process_depth == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth,
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& new_container_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, *initial_regs, ep_idx, r)
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(krnl).inv()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& final(lctx).no_locks_held()
            &&& !(r is SuccessThreeUsize)
            &&& !(new_container_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx) is Success)
            &&& r == new_container_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx)
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            &&& *final(steps) == *old(steps)
            &&& e.source_range == spec_va_range_4k(va, range)
            &&& e.source_range.wf()
            &&& 0 < range <= (usize::MAX - 9) / 3 && range <= usize::MAX / 4096 && va_4k_valid(va) && index_valid(NUM_CPUS, transfer_cpu_id)
            &&& va < usize::MAX - range * 4096 && va_4k_range_valid(va, range)
            &&& process_quota_4k <= funding_page_count && funding_page_count <= usize::MAX - 9 - 3 * range
            &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ctn_mp: final(krnl).ctn_mp, prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, ..old(steps).snapshot_k() })
            &&& final(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id)
            &&& final(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
            &&& final(krnl).ctn_mp.unchanged_except(&old(steps).snapshot_k().ctn_mp, e.parent_container_ptr)
            &&& final(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, e.parent_process_ptr)
            &&& final(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, e.current_thread_ptr)
            &&& old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None
            &&& old(steps).snapshot_k().ctn_mp.spec_index(e.parent_container_ptr).locking_thread() is None
            &&& old(steps).snapshot_k().prc_mp.spec_index(e.parent_process_ptr).locking_thread() is None
            &&& old(steps).snapshot_k().thrd_mp.spec_index(e.current_thread_ptr).locking_thread() is None
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view()
            &&& final(krnl).ctn_mp.spec_index(e.parent_container_ptr).view() == old(steps).snapshot_k().ctn_mp.spec_index(e.parent_container_ptr).view()
            &&& final(krnl).ctn_mp.spec_index(e.parent_container_ptr).view_rodata() == old(steps).snapshot_k().ctn_mp.spec_index(e.parent_container_ptr).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(e.parent_container_ptr).view_ghost() == old(steps).snapshot_k().ctn_mp.spec_index(e.parent_container_ptr).view_ghost()
            &&& final(krnl).prc_mp.spec_index(e.parent_process_ptr).view() == old(steps).snapshot_k().prc_mp.spec_index(e.parent_process_ptr).view()
            &&& final(krnl).prc_mp.spec_index(e.parent_process_ptr).view_rodata() == old(steps).snapshot_k().prc_mp.spec_index(e.parent_process_ptr).view_rodata()
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(e.current_thread_ptr).view()
            &&& final(krnl).inv()
            &&& final(lctx).kernel_view_locking_state() is Acquire
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), final(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), final(krnl))
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(e.current_thread_ptr)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container == e.parent_container_ptr
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(e.parent_process_ptr)
            &&& !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() && !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)
            &&& final(lctx).page_lock_map().dom().is_empty() && final(lctx).endpoint_lock_map().dom().is_empty() && final(lctx).pagetable_lock_map().dom().is_empty() && final(lctx).pagetable_window_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty() && final(lctx).pcid_allocator_lock_map().dom().is_empty() && final(lctx).cpu_set_lock_map().dom().is_empty()
            &&& final(lctx).iommu_table_lock_map().dom().is_empty() && final(lctx).iommu_root_table_lock_map().dom().is_empty() && final(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k) && final(lctx).holds_no_allocator_locks(PageSize::SZ2m) && final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= set![e.parent_container_ptr]
            &&& final(lctx).process_lock_map().dom() =~= set![e.parent_process_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.current_thread_ptr]
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& e.cpu_lock_perm.view().state() is WriteLock
            &&& e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.cpu_lock_perm.view().lock_id() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
            &&& final(krnl).ctn_mp.dom().contains(e.parent_container_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).container_lock_map(), e.parent_container_ptr, TypedLockMode::Write)
            &&& !final(krnl).ctn_mp.spec_index(e.parent_container_ptr).being_killed()
            &&& !old(steps).snapshot_k().ctn_mp.spec_index(e.parent_container_ptr).being_killed()
            &&& final(krnl).ctn_mp.spec_index(e.parent_container_ptr).lock_process_owner_u() == Some(LockOwnerId::Some(final(krnl).prc_mp.spec_index(e.parent_process_ptr).view_rodata().view().depth))
            &&& !final(krnl).ctn_mp.spec_index(e.parent_container_ptr).view().zombie
            &&& final(krnl).ctn_mp.spec_index(e.parent_container_ptr).view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH
            &&& final(krnl).ctn_mp.spec_index(e.parent_container_ptr).view_rodata().view().cpu_set == e.parent_cpu_set
            &&& !final(krnl).ctn_mp.spec_index(e.parent_container_ptr).view_ghost().owned_processes.view().is_empty()
            &&& e.container_lock_perm.view().state() is WriteLock
            &&& e.container_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.container_lock_perm.view().lock_id() == final(krnl).ctn_mp.spec_index(e.parent_container_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).prc_mp.dom().contains(e.parent_process_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.parent_process_ptr, TypedLockMode::Write)
            &&& !final(krnl).prc_mp.spec_index(e.parent_process_ptr).being_killed()
            &&& !old(steps).snapshot_k().prc_mp.spec_index(e.parent_process_ptr).being_killed()
            &&& final(krnl).prc_mp.spec_index(e.parent_process_ptr).view_rodata().view().owning_container == e.parent_container_ptr
            &&& (final(krnl).prc_mp.spec_index(e.parent_process_ptr).view().state.view() is Running || final(krnl).prc_mp.spec_index(e.parent_process_ptr).view().state.view() is Zombie)
            &&& !old(steps).snapshot_k().prc_mp.spec_index(e.parent_process_ptr).view().zombie
            &&& e.process_lock_perm.view().state() is WriteLock
            &&& e.process_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.process_lock_perm.view().lock_id() == final(krnl).prc_mp.spec_index(e.parent_process_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).thrd_mp.dom().contains(e.current_thread_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.current_thread_ptr, TypedLockMode::Write)
            &&& !final(krnl).thrd_mp.spec_index(e.current_thread_ptr).being_killed()
            &&& !old(steps).snapshot_k().thrd_mp.spec_index(e.current_thread_ptr).being_killed()
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().owning_container == e.parent_container_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().owning_proc == e.parent_process_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().proc_pagetable_ptr == e.source_pagetable_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().state == (ThreadState::RUNNING { cpu_id: cpu_id })
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().temp_alloc_clean()
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().syscall_progress.view() is None
            &&& !final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().exited.view()
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().free_quota_pending_clean()
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().quota_4k >= 9 + funding_page_count + 3 * range
            &&& final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().quota_2m >= 2
            &&& ep_idx is Some ==> old(steps).snapshot_k().thrd_mp.spec_index(e.current_thread_ptr).view().endpoint_descriptors.wf()
            &&& ep_idx is Some ==> e.endpoint is Some && e.endpoint == final(krnl).thrd_mp.spec_index(e.current_thread_ptr).view().endpoint_descriptors.spec_index(ep_idx->Some_0)
            &&& ep_idx is None ==> e.endpoint is None
            &&& e.thread_lock_perm.view().state() is WriteLock
            &&& e.thread_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.thread_lock_perm.view().lock_id() == final(krnl).thrd_mp.spec_index(e.current_thread_ptr).locking_thread()->Write_lock_id
        }),
{
    proof {
        assert(!krnl.prc_mp.spec_index(parent_prc_ptr).being_killed() ==> typed_lock_map_ids_lt(lctx.container_lock_map(), krnl.prc_mp.lock_id_by_key(parent_prc_ptr))) by { process_perms_wf_at(krnl.prc_mp, parent_prc_ptr); };
    }
    let process_res = krnl.wlock_process_unless_killed(parent_prc_ptr, Ghost(cpu_id), Tracked(&mut *lctx));
    if process_res.is_none() {
        krnl.wunlock_container(parent_ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(parent_ctn_ptr), Some(parent_prc_ptr), None, None, None, None);
            new_container_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, *initial_regs, ep_idx,
                RetValueType::ErrorProcessKilled);
            new_container_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx, RetValueType::ErrorProcessKilled);
        }
        return Err(RetValueType::ErrorProcessKilled);
    }
    let Tracked(process_lock_perm) = process_res.unwrap();
    let thread_res = krnl.wlock_current_running_thread_unless_killed(current_thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        krnl.wunlock_process(parent_prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
        krnl.wunlock_container(parent_ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(parent_ctn_ptr), Some(parent_prc_ptr), Some(current_thrd_ptr), None, None, None);
            new_container_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, *initial_regs, ep_idx,
                RetValueType::ErrorThreadKilled);
            new_container_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx, RetValueType::ErrorThreadKilled);
        }
        return Err(RetValueType::ErrorThreadKilled);
    }
    let Tracked(thread_lock_perm) = thread_res.unwrap();
    let thread = krnl.thrd_mp.borrow_typed(current_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm));
    let quota_4k = thread.quota_4k;
    let quota_2m = thread.quota_2m;
    let source_pagetable_ptr = thread.proc_pagetable_ptr;
    let endpoint_option = match ep_idx { Some(index) => *thread.endpoint_descriptors.get(index), None => None };
    let endpoint_missing = ep_idx.is_some() && endpoint_option.is_none();
    let required_4k = 9usize + funding_page_count + 3 * range;
    let quota_available = quota_4k >= required_4k && quota_2m >= 2;
    if endpoint_missing || !quota_available {
        let error = if endpoint_missing { RetValueType::Error } else { RetValueType::ErrorNoQuota };
        krnl.wunlock_thread(current_thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_process(parent_prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
        krnl.wunlock_container(parent_ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(parent_ctn_ptr), Some(parent_prc_ptr), Some(current_thrd_ptr), None, None, None);
            new_container_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, *initial_regs, ep_idx,
                error);
            new_container_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx, error);
        }
        return Err(error);
    }
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
    Ok(NewContainerOwnersLocked {
        parent_container_ptr: parent_ctn_ptr, parent_process_ptr: parent_prc_ptr, current_thread_ptr: current_thrd_ptr, source_pagetable_ptr, parent_cpu_set, source_range, endpoint: endpoint_option,
        cpu_lock_perm: Tracked(cpu_lock_perm), container_lock_perm: Tracked(container_lock_perm), process_lock_perm: Tracked(process_lock_perm),
        thread_lock_perm: Tracked(thread_lock_perm),
    })
}

/// With page table `root` read-held through `big` and no window held: `ret.0` reports whether the kernel half of `root`
/// ends below `range`, in which case the existing windows of `root` over `range` are write-locked and kept held; `ret.1`
/// reports whether in addition every page of `range` is mapped present.
pub(super) fn new_container_lock_source_windows(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, root: RwLockPageTableRoot, range: &VaRange4K, Tracked(big): Tracked<&LockPerm>,
) -> (ret: (bool, bool, Tracked<Map<WindowVa, LockPerm>>))
    requires
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(root),
        range.wf(),
        range.len > 0,
        old(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
            ==> old(krnl).thrd_mp.spec_index(held_thread).being_killed() || !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Read),
        big.state() is ReadLock && big.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(root).is_init(),
        old(krnl).pt_mp.spec_index(root).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(root).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), big.lock_id()),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() == old(lctx).kernel_view_locking_state(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        nonwindow_typed_lock_maps_unchanged(old(lctx), final(lctx)),
        *final(krnl) == (KernelK { pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, ..*old(krnl) }),
        final(krnl).pt_mp.unchanged_except(&old(krnl).pt_mp, root),
        final(krnl).pt_mp.spec_index(root).locking_thread() == old(krnl).pt_mp.spec_index(root).locking_thread(),
        final(krnl).pt_mp.spec_index(root).view() == old(krnl).pt_mp.spec_index(root).view(),
        final(krnl).pt_mp.spec_index(root).being_killed() == old(krnl).pt_mp.spec_index(root).being_killed(),
        final(krnl).pt_lower.view() =~= old(krnl).pt_lower.view().insert(root, final(krnl).pt_lower.view().spec_index(root)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_4k() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).mapping_4k(),
        ret.0 == (final(krnl).pt_mp.spec_index(root).view().higher.kernel_l4_end <= spec_v2l4index(range.start)),
        ret.1 == (ret.0 && forall|j: int| #![trigger range.view().spec_index(j)] 0 <= j < range.len ==> {
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_4k().dom().contains(range.view().spec_index(j))
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_4k().spec_index(range.view().spec_index(j)).present
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_4k().spec_index(range.view().spec_index(j)).is_io
        }),
        !ret.0 ==> *final(krnl) == *old(krnl) && final(lctx).pagetable_window_lock_map().dom().is_empty(),
        ret.0 ==> kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl)),
        ret.0 ==> kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, final(krnl).ep_mp),
        ret.0 ==> kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl)),
        ret.0 ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.pagetable_window_locks, *range, final(lctx).thread_id()),
        ret.0 ==> pagetable_range_windows_unlocked(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.pagetable_window_locks, *range),
        ret.0 ==> pagetable_window_locks_after_unlocking_range(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.pagetable_window_locks, *range) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.pagetable_window_locks,
        ret.0 ==> forall|w: WindowVa| #![trigger va_range_2m_windows(*range).contains(w)]
            va_range_2m_windows(*range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> ret.2.view().dom().contains(w),
        ret.0 ==> forall|w: WindowVa| #![trigger ret.2.view().dom().contains(w)] ret.2.view().dom().contains(w) ==> {
            &&& va_range_2m_windows(*range).contains(w)
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (root, w), TypedLockMode::Write)
            &&& ret.2.view().index(w).state() is WriteLock
            &&& ret.2.view().index(w).thread_id() == final(lctx).thread_id()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.l2_owner(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thread_id: ret.2.view().index(w).thread_id(), lock_id: ret.2.view().index(w).lock_id() })
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_leaves_present(w)
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.window_stale_cpus.dom().contains((whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
        },
        ret.0 ==> forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == root && ret.2.view().dom().contains(w)),
{
    let start_indices = va2index(range.start);
    proof { assert(krnl.pt_mp.perms_wf()) by { pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); }; }
    let pagetable = krnl.pt_mp.borrow_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(big));
    proof { kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id()); }
    if pagetable.higher.kernel_l4_end > start_indices.0 {
        let tracked empty_perms: Map<WindowVa, LockPerm> = Map::tracked_empty();
        proof { pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), root); }
        return (false, false, Tracked(empty_perms));
    }
    let Tracked(window_perms) = krnl.lock_pagetable_range_existing_windows::<false>(root, range, Tracked(big), Tracked(&mut *lctx));
    let (present, ram) = share_mapping_4k_source_precheck(krnl, range, root, Tracked(&*lctx), Tracked(big));
    let ready = present && ram;
    (true, ready, Tracked(window_perms))
}
} // verus!
