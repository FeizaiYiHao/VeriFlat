use vstd::prelude::*;
use crate::*;
use super::syscall_new_container::NewContainerOwnersLocked;
use super::syscall_new_container_spec::*;
use super::syscall_new_container_trace::*;

verus! {
/// Takes the cpu and container locks of the first section and locks the caller's process and thread, rejecting every failing
/// check with all locks released, the container first, and the release step; otherwise returns the four locks held with the
/// caller's quota and endpoint slot checked. `pre` is the call's entry state.
pub(super) fn new_container_lock_process_and_thread(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    va: usize, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, edp_idx: Option<EndpointIdx>,
    source_range: VaRange4k, parent_ctn_ptr: RwLockContainerPtr, parent_prc_ptr: RwLockProcessPtr,
    current_thrd_ptr: RwLockThreadPtr, parent_cpu_set: RwLockCpuSetPtr, Tracked(cpu_lock_perm): Tracked<LockPerm>,
    Tracked(container_lock_perm): Tracked<LockPerm>, Ghost(pre): Ghost<KernelK>,
) -> (ret: Result<NewContainerOwnersLocked, RetValueType>)
    requires
        old(steps).snapshot_k() == *old(krnl),
        new_container_first_section_passed(pre, cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr),
        index_valid(NUM_CPUS, cpu_id),
        edp_idx is Some ==> edp_idx_valid(edp_idx->Some_0),
        cpu_id == old(lctx).cpu_id(),
        old(steps).snapshot_k().inv(),
        source_range == spec_va_range_4k(va, range),
        source_range.wf(),
        0 < range <= (usize::MAX - 9) / 3 && range <= usize::MAX / 4096 && va_4k_valid(va) && index_valid(NUM_CPUS, transfer_cpu_id),
        va < usize::MAX - range * 4096 && va_4k_range_valid(va, range),
        process_quota_4k <= funding_page_count && funding_page_count <= usize::MAX - 9 - 3 * range,
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, ..old(steps).snapshot_k() }),
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is InStep,
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).wlocked_by_thread(cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).value.killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.killer_info(),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view() == old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).view(),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata() == old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).view_rodata(),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_ghost() == old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).view_ghost(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == parent_ctn_ptr,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(parent_prc_ptr),
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() && !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(lctx).page_lock_map().dom().is_empty() && old(lctx).endpoint_lock_map().dom().is_empty() && old(lctx).pagetable_lock_map().dom().is_empty() && old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty() && old(lctx).pcid_allocator_lock_map().dom().is_empty() && old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty() && old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty() && old(lctx).process_lock_map().dom().is_empty() && old(lctx).thread_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k) && old(lctx).holds_no_allocator_locks(PageSize::SZ2m) && old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr],
        old(lctx).container_lock_map().index(parent_ctn_ptr).lock_id == dynamic_container_lock_id(parent_ctn_ptr, old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth,
            LockOwnerId::Some(old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth)),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed() && !old(steps).snapshot_k().ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().zombie,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth)),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().cpu_set == parent_cpu_set,
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        container_lock_perm.state() is WriteLock && container_lock_perm.thread_id() == old(lctx).thread_id(),
        container_lock_perm.token() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(parent_prc_ptr),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().owning_ctn == parent_ctn_ptr,
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().prc_depth,
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().ctn_depth == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().ctn_depth == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().ctn_depth,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_depth == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth,
    ensures
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(*old(krnl)), new_u: kernel_k_to_kernel_u(*final(krnl)) })
            &&& container_release_step_pre(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
            &&& container_release_step(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id)
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(krnl).inv()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& final(lctx).no_locks_held()
            &&& !(r is SuccessThreeUsize || r is Success || r is CpuIdle || r is ErrorContainerKilled || r is ErrorContainerLockOrderConflict)
            &&& r == new_container_syscall_result(kernel_k_to_kernel_u(pre), kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx)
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
            &&& final(krnl).cpu_op == old(steps).snapshot_k().cpu_op
            &&& final(krnl).ctn_mp.unchanged_except(&old(steps).snapshot_k().ctn_mp, e.parent_ctn_ptr)
            &&& final(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, e.parent_prc_ptr)
            &&& final(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, e.current_thrd_ptr)
            &&& old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)
            &&& old(steps).snapshot_k().ctn_mp.spec_index(e.parent_ctn_ptr).wlocked_by_thread(cpu_id)
            &&& e.parent_ctn_ptr == parent_ctn_ptr && e.parent_prc_ptr == parent_prc_ptr && e.current_thrd_ptr == current_thrd_ptr
            &&& old(steps).snapshot_k().prc_mp.spec_index(e.parent_prc_ptr).locking_thread() is None
            &&& old(steps).snapshot_k().thrd_mp.spec_index(e.current_thrd_ptr).locking_thread() is None
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view()
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view() == old(steps).snapshot_k().ctn_mp.spec_index(e.parent_ctn_ptr).view()
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata() == old(steps).snapshot_k().ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_ghost() == old(steps).snapshot_k().ctn_mp.spec_index(e.parent_ctn_ptr).view_ghost()
            &&& final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view() == old(steps).snapshot_k().prc_mp.spec_index(e.parent_prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view_rodata() == old(steps).snapshot_k().prc_mp.spec_index(e.parent_prc_ptr).view_rodata()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view() == old(steps).snapshot_k().thrd_mp.spec_index(e.current_thrd_ptr).view()
            &&& final(krnl).inv()
            &&& final(lctx).lock_phase() is Acquire
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), final(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), final(krnl))
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(e.current_thrd_ptr)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == e.parent_ctn_ptr
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(e.parent_prc_ptr)
            &&& !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() && !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)
            &&& final(lctx).page_lock_map().dom().is_empty() && final(lctx).endpoint_lock_map().dom().is_empty() && final(lctx).pagetable_lock_map().dom().is_empty() && final(lctx).pagetable_window_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty() && final(lctx).pcid_allocator_lock_map().dom().is_empty() && final(lctx).cpu_set_lock_map().dom().is_empty()
            &&& final(lctx).iommu_table_lock_map().dom().is_empty() && final(lctx).iommu_root_table_lock_map().dom().is_empty() && final(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
            &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k) && final(lctx).holds_no_allocator_locks(PageSize::SZ2m) && final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= set![e.parent_ctn_ptr]
            &&& final(lctx).process_lock_map().dom() =~= set![e.parent_prc_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.current_thrd_ptr]
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& e.cpu_lock_perm.view().state() is WriteLock
            &&& e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.cpu_lock_perm.view().token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
            &&& final(krnl).ctn_mp.dom().contains(e.parent_ctn_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).container_lock_map(), e.parent_ctn_ptr, TypedLockMode::Write)
            &&& !final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).being_killed()
            &&& !old(steps).snapshot_k().ctn_mp.spec_index(e.parent_ctn_ptr).being_killed()
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view_rodata().view().depth))
            &&& !final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view().zombie
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata().view().cpu_set == e.parent_cpu_set
            &&& !final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_ghost().owned_prcs.view().is_empty()
            &&& e.ctn_lock_perm.view().state() is WriteLock
            &&& e.ctn_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.ctn_lock_perm.view().token() == final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).prc_mp.dom().contains(e.parent_prc_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.parent_prc_ptr, TypedLockMode::Write)
            &&& !final(krnl).prc_mp.spec_index(e.parent_prc_ptr).being_killed()
            &&& !old(steps).snapshot_k().prc_mp.spec_index(e.parent_prc_ptr).being_killed()
            &&& final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view_rodata().view().owning_ctn == e.parent_ctn_ptr
            &&& (final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view().state.view() is Running || final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view().state.view() is Zombie)
            &&& !old(steps).snapshot_k().prc_mp.spec_index(e.parent_prc_ptr).view().zombie
            &&& e.prc_lock_perm.view().state() is WriteLock
            &&& e.prc_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.prc_lock_perm.view().token() == final(krnl).prc_mp.spec_index(e.parent_prc_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).thrd_mp.dom().contains(e.current_thrd_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.current_thrd_ptr, TypedLockMode::Write)
            &&& !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).being_killed()
            &&& !old(steps).snapshot_k().thrd_mp.spec_index(e.current_thrd_ptr).being_killed()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().owning_ctn == e.parent_ctn_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().owning_prc == e.parent_prc_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().prc_pt_ptr == e.source_pt_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: cpu_id })
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().temp_alloc_empty()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().reserved_pcid.view() is None
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().syscall_progress.view() is None
            &&& !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().exited.view()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().free_quota_pending_empty()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().quota_4k >= 9 + funding_page_count + 3 * range
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().quota_2m >= 2
            &&& edp_idx is Some ==> old(steps).snapshot_k().thrd_mp.spec_index(e.current_thrd_ptr).view().edp_descriptors.wf()
            &&& edp_idx is Some ==> e.edp_ptr is Some && e.edp_ptr == final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx->Some_0)
            &&& edp_idx is None ==> e.edp_ptr is None
            &&& e.thrd_lock_perm.view().state() is WriteLock
            &&& e.thrd_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.thrd_lock_perm.view().token() == final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).locking_thread()->Write_lock_id
        }),
{
    hide(Set::is_empty);
    assert(!old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); };
    assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
        cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
    };
    proof {
        assert(!krnl.prc_mp.spec_index(parent_prc_ptr).being_killed() ==> typed_lock_map_ids_lt(lctx.container_lock_map(), LockId {
            ctn_owner: krnl.prc_mp.spec_index(parent_prc_ptr).container_depth(), prc_owner: krnl.prc_mp.spec_index(parent_prc_ptr).process_depth(),
            major: krnl.prc_mp.spec_index(parent_prc_ptr).view().current_lock_major(), minor: seq![parent_prc_ptr] })) by { process_objects_wf_at(krnl.prc_mp, parent_prc_ptr); };
    }
    let process_res = krnl.wlock_process_unless_killed(parent_prc_ptr, Ghost(cpu_id), Tracked(&mut *lctx));
    if process_res.is_none() {
        krnl.wunlock_container(parent_ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, parent_ctn_ptr);
            new_container_result_after_lock_from_k(&pre, old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx,
                parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, RetValueType::ErrorProcessKilled);
        }
        return Err(RetValueType::ErrorProcessKilled);
    }
    let Tracked(process_lock_perm) = process_res.unwrap();
    let thread_res = krnl.wlock_current_running_thread_unless_killed(current_thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        krnl.wunlock_container(parent_ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_process(parent_prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, parent_ctn_ptr);
            new_container_result_after_lock_from_k(&pre, old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx,
                parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, RetValueType::ErrorThreadKilled);
        }
        return Err(RetValueType::ErrorThreadKilled);
    }
    let Tracked(thread_lock_perm) = thread_res.unwrap();
    let thread = krnl.thrd_mp.borrow_typed(current_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm));
    let quota_4k = thread.quota_4k;
    let quota_2m = thread.quota_2m;
    let source_pagetable_ptr = thread.prc_pt_ptr;
    let endpoint_option = match edp_idx { Some(index) => *thread.edp_descriptors.get(index), None => None };
    let endpoint_missing = edp_idx.is_some() && endpoint_option.is_none();
    let required_4k = 9usize + funding_page_count + 3 * range;
    let quota_available = quota_4k >= required_4k && quota_2m >= 2;
    if endpoint_missing || !quota_available {
        let error = if endpoint_missing { RetValueType::Error } else { RetValueType::ErrorNoQuota };
        krnl.wunlock_container(parent_ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_thread(current_thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_process(parent_prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, parent_ctn_ptr);
            new_container_result_after_lock_from_k(&pre, old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx,
                parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, error);
        }
        return Err(error);
    }
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    Ok(NewContainerOwnersLocked {
        parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, source_pt_ptr: source_pagetable_ptr, parent_cpu_set, source_range, edp_ptr: endpoint_option,
        cpu_lock_perm: Tracked(cpu_lock_perm), ctn_lock_perm: Tracked(container_lock_perm), prc_lock_perm: Tracked(process_lock_perm),
        thrd_lock_perm: Tracked(thread_lock_perm),
    })
}

/// With page table `root` read-held through `big` and no window held: `ret.0` reports whether the kernel half of `root`
/// ends below `range`, in which case the existing windows of `root` over `range` are write-locked and kept held; `ret.1`
/// reports whether in addition every page of `range` is mapped present.
pub(super) fn new_container_lock_source_windows(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, root: RwLockPageTableRoot, range: &VaRange4k, Tracked(big): Tracked<&LockPerm>,
) -> (ret: (bool, bool, Tracked<Map<WindowVa, LockPerm>>))
    requires
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(root),
        range.wf(),
        range.len > 0,
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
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
        old(krnl).pt_mp.spec_index(root).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), big.token()),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() == old(lctx).lock_phase(),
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
        ret.0 ==> kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp),
        ret.0 ==> kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl)),
        ret.0 ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.pt_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.pt_window_locks, *range, final(lctx).thread_id()),
        ret.0 ==> pagetable_range_windows_unlocked(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.pt_window_locks, *range),
        ret.0 ==> pagetable_window_locks_after_unlocking_range(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.pt_window_locks, *range) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.pt_window_locks,
        ret.0 ==> forall|w: WindowVa| #![trigger va_range_2m_windows(*range).contains(w)]
            va_range_2m_windows(*range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> ret.2.view().dom().contains(w),
        ret.0 ==> forall|w: WindowVa| #![trigger ret.2.view().dom().contains(w)] ret.2.view().dom().contains(w) ==> {
            &&& va_range_2m_windows(*range).contains(w)
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (root, w), TypedLockMode::Write)
            &&& ret.2.view().index(w).state() is WriteLock
            &&& ret.2.view().index(w).thread_id() == final(lctx).thread_id()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: ret.2.view().index(w).thread_id(), lock_id: ret.2.view().index(w).token() })
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_leaves_present(w)
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.window_stale_cpus.dom().contains((whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
        },
        ret.0 ==> forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == root && ret.2.view().dom().contains(w)),
{
    let start_indices = va2index(range.start);
    proof { assert(krnl.pt_mp.perms_wf()) by { pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); }; }
    let pagetable = krnl.pt_mp.borrow_typed(root, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(big));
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
