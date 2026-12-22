use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_spec::*;
use super::syscall_ipc_trace::*;
use super::syscall_ipc_pages_fill::ipc_pages_fill_target_page;

verus! {
/// Builds the missing L4, L3 and L2 directories of every target page of a pages rendezvous under the write-held target page table,
/// one `Share4kDirectory` step per new directory, then downgrades the target page table to read and returns the read lock and the target
/// window locks: the existing ones and those minted with each new L2.
fn ipc_pages_fill_target(
    krnl: &mut KernelK, source_range: &VaRange4k, target_range: &VaRange4k, source_thread: RwLockThreadPtr, target_thread: RwLockThreadPtr,
    cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, peer_thrd_ptr: RwLockThreadPtr,
    source_process: RwLockProcessPtr, source_container: RwLockContainerPtr, source_pagetable: RwLockPageTableRoot, target_process: RwLockProcessPtr,
    target_container: RwLockContainerPtr, target_pagetable: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>,
    Tracked(current_thread_lock_perm): Tracked<&LockPerm>, Tracked(peer_thread_lock_perm): Tracked<&LockPerm>,
    target_allocator: RwLockPageAllocatorPtr, Tracked(source_pagetable_lock_perm): Tracked<&LockPerm>, Tracked(target_pagetable_lock_perm): Tracked<LockPerm>,
    Ghost(source_windows): Ghost<Map<WindowVa, LockPerm>>, Tracked(target_windows): Tracked<Map<WindowVa, LockPerm>>,
) -> (ret: (Tracked<LockPerm>, Tracked<Map<WindowVa, LockPerm>>))
    requires
        old(krnl).inv(),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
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
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        current_thrd_ptr != peer_thrd_ptr,
        source_thread == current_thrd_ptr && target_thread == peer_thrd_ptr || source_thread == peer_thrd_ptr && target_thread == current_thrd_ptr,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0, directory: Map4kDirectory::None, origin: Share4kOrigin::IpcPages { peer: peer_thrd_ptr } }),
        old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if source_thread == current_thrd_ptr { IpcWait::Receive } else { IpcWait::Send } }),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        old(krnl).edp_mp.dom().contains(edp_ptr),
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(source_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(source_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(source_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(source_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(source_thread).view().owning_prc == source_process,
        old(krnl).thrd_mp.spec_index(source_thread).view().owning_ctn == source_container,
        old(krnl).thrd_mp.spec_index(source_thread).view().prc_pt_ptr == source_pagetable,
        !old(krnl).thrd_mp.spec_index(target_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(target_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process,
        old(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn == target_container,
        old(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable,
        source_process != target_process,
        old(krnl).prc_mp.dom().contains(source_process),
        old(krnl).prc_mp.dom().contains(target_process),
        !old(krnl).prc_mp.spec_index(source_process).view().zombie,
        !old(krnl).prc_mp.spec_index(target_process).view().zombie,
        old(krnl).prc_mp.spec_index(source_process).view().pt_ptr == source_pagetable,
        old(krnl).prc_mp.spec_index(target_process).view().pt_ptr == target_pagetable,
        source_pagetable != target_pagetable,
        old(krnl).pt_mp.dom().contains(source_pagetable),
        old(krnl).pt_mp.dom().contains(target_pagetable),
        old(krnl).pt_mp.spec_index(source_pagetable).view().higher.prc_ptr == source_process,
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_range.wf(),
        target_range.wf(),
        source_range.len == target_range.len,
        source_range.len > 0,
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Write),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        target_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        target_pagetable_lock_perm.state() is WriteLock,
        target_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(target_pagetable).locking_thread()->Write_lock_id,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).leaves_present(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.hidden_l1_tables_in_locked_windows(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && target_windows.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> target_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger target_windows.dom().contains(w)] target_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& target_windows.index(w).state() is WriteLock
                &&& target_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: target_windows.index(w).thread_id(), lock_id: target_windows.index(w).token() })
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& old(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(old(krnl), source_pagetable, target_container, source_range),
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(target_range.view().spec_index(j))
            },
        thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(target_thread)) >= 3 * target_range.len,
        share_4k_objects_k(*old(krnl), cpu_id).source_thrd == source_thread && share_4k_objects_k(*old(krnl), cpu_id).quota_thrd == target_thread,
        share_4k_objects_k(*old(krnl), cpu_id).target == target_process && share_4k_objects_k(*old(krnl), cpu_id).target_ctn == target_container,
        share_4k_objects_k(*old(krnl), cpu_id).transfer_source is None,
        old(krnl).ctn_mp.dom().contains(target_container),
        old(krnl).ctn_mp.spec_index(target_container).view_rodata().view().allc_ptr_4k == target_allocator,
        old(krnl).allc_4k_mp.dom().contains(target_allocator),
        old(krnl).prc_mp.spec_index(target_process).view_rodata().view().owning_ctn == target_container,
        old(krnl).prc_mp.spec_index(target_process).view_rodata().view().pt_ptr == target_pagetable,
        !thread_is_dangling(old(krnl).thrd_mp.spec_index(target_thread)),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 3 * target_range.len + 1,
        forall|j: int| #![trigger final(steps).view()[j]] 0 <= j < old(steps).view().len() ==> final(steps).view()[j] == old(steps).view()[j],
        forall|j: int| #![trigger final(steps).view()[j]] old(steps).view().len() <= j < final(steps).view().len()
            ==> share_4k_middle_step(final(steps).view()[j], cpu_id) || ipc_pages_downgrade_step_pre(final(steps).view()[j].old_u, cpu_id) && ipc_pages_downgrade_step(final(steps).view()[j].old_u, final(steps).view()[j].new_u, cpu_id),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        final(lctx).container_lock_map().dom().is_empty(),
        final(lctx).process_lock_map().dom().is_empty(),
        final(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        final(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_counter_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).iommu_root_table_lock_map().dom().is_empty(),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        final(lctx).pcid_needflush_lock_map().dom().is_empty(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == final(lctx).cpu_id(),
        current_thrd_ptr != peer_thrd_ptr,
        source_thread == current_thrd_ptr && target_thread == peer_thrd_ptr || source_thread == peer_thrd_ptr && target_thread == current_thrd_ptr,
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == final(lctx).thread_id(),
        current_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0,
            directory: final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_directory, origin: Share4kOrigin::IpcPages { peer: peer_thrd_ptr } }),
        final(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if source_thread == current_thrd_ptr { IpcWait::Receive } else { IpcWait::Send } }),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == final(lctx).thread_id(),
        peer_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        !final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        !final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        final(krnl).edp_mp.dom().contains(edp_ptr),
        typed_lock_map_contains_mode(final(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        !final(krnl).thrd_mp.spec_index(source_thread).being_killed(),
        final(krnl).thrd_mp.spec_index(source_thread).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(source_thread).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(source_thread).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(source_thread).view().owning_prc == source_process,
        final(krnl).thrd_mp.spec_index(source_thread).view().owning_ctn == source_container,
        final(krnl).thrd_mp.spec_index(source_thread).view().prc_pt_ptr == source_pagetable,
        !final(krnl).thrd_mp.spec_index(target_thread).being_killed(),
        final(krnl).thrd_mp.spec_index(target_thread).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process,
        final(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn == target_container,
        final(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable,
        source_process != target_process,
        final(krnl).prc_mp.dom().contains(source_process),
        final(krnl).prc_mp.dom().contains(target_process),
        !final(krnl).prc_mp.spec_index(source_process).view().zombie,
        !final(krnl).prc_mp.spec_index(target_process).view().zombie,
        final(krnl).prc_mp.spec_index(source_process).view().pt_ptr == source_pagetable,
        final(krnl).prc_mp.spec_index(target_process).view().pt_ptr == target_pagetable,
        source_pagetable != target_pagetable,
        final(krnl).pt_mp.dom().contains(source_pagetable),
        final(krnl).pt_mp.dom().contains(target_pagetable),
        final(krnl).pt_mp.spec_index(source_pagetable).view().higher.prc_ptr == source_process,
        final(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_range.wf(),
        target_range.wf(),
        source_range.len == target_range.len,
        source_range.len > 0,
        final(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == final(lctx).thread_id(),
        final(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        ret.0.view().thread_id() == final(lctx).thread_id(),
        ret.0.view().state() is ReadLock,
        final(krnl).pt_mp.spec_index(target_pagetable).read_lock_perm_match(&ret.0.view()),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && ret.1.view().dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> ret.1.view().dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == final(lctx).thread_id()
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger ret.1.view().dom().contains(w)] ret.1.view().dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& ret.1.view().index(w).state() is WriteLock
                &&& ret.1.view().index(w).thread_id() == final(lctx).thread_id()
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: ret.1.view().index(w).thread_id(), lock_id: ret.1.view().index(w).token() })
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& final(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(final(krnl), source_pagetable, target_container, source_range),
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(target_range.view().spec_index(j))
            },
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& final(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
            },
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view(),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_descriptors.view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        final(krnl).edp_mp.spec_index(edp_ptr) == old(krnl).edp_mp.spec_index(edp_ptr),
        final(krnl).ctn_mp.dom().contains(target_container),
        final(krnl).ctn_mp.spec_index(target_container).view_rodata() == old(krnl).ctn_mp.spec_index(target_container).view_rodata(),
{
    hide(Set::is_empty);
    let tracked mut window_perms = target_windows;
    let range_len = target_range.len;
    let start_indices = va2index(target_range.start);
    let end_indices = va2index(target_range.index(range_len - 1));
    proof { held_kernel_objects_unchanged_reflexive(krnl, lctx); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable); }
    let mut i: usize = 0;
    while i < range_len
        invariant
            krnl.inv(),
            lctx.lock_phase() is Acquire,
            typed_lock_maps_aligned(krnl, lctx),
            nonwindow_typed_lock_maps_unchanged(old(lctx), lctx),
            lctx.cpu_id() == old(lctx).cpu_id(),
            lctx.thread_id() == old(lctx).thread_id(),
            steps.snapshot_k() == *krnl,
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            old(steps).view().len() <= steps.view().len() <= old(steps).view().len() + 3 * i,
            forall|j: int| #![trigger steps.view()[j]] 0 <= j < old(steps).view().len() ==> steps.view()[j] == old(steps).view()[j],
            forall|j: int| #![trigger steps.view()[j]] old(steps).view().len() <= j < steps.view().len()
                ==> share_4k_middle_step(steps.view()[j], cpu_id) || ipc_pages_downgrade_step_pre(steps.view()[j].old_u, cpu_id) && ipc_pages_downgrade_step(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id),
            share_4k_objects_k(*krnl, cpu_id) == share_4k_objects_k(*old(krnl), cpu_id),
            share_4k_objects_k(*old(krnl), cpu_id).source_thrd == source_thread && share_4k_objects_k(*old(krnl), cpu_id).quota_thrd == target_thread,
            share_4k_objects_k(*old(krnl), cpu_id).target == target_process && share_4k_objects_k(*old(krnl), cpu_id).target_ctn == target_container,
            share_4k_objects_k(*old(krnl), cpu_id).transfer_source is None,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            current_thrd_ptr != peer_thrd_ptr,
            source_thread == current_thrd_ptr && target_thread == peer_thrd_ptr || source_thread == peer_thrd_ptr && target_thread == current_thrd_ptr,
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
            current_thread_lock_perm.state() is WriteLock,
            current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0, directory: Map4kDirectory::None, origin: Share4kOrigin::IpcPages { peer: peer_thrd_ptr } }),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
            peer_thread_lock_perm.state() is WriteLock,
            peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
            old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(target_thread).being_killed(),
            old(krnl).thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process,
            old(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn == target_container,
            old(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable,
            source_pagetable != target_pagetable,
            target_range.wf(),
            source_range.len > 0,
            typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
            typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Write),
            target_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
            target_pagetable_lock_perm.state() is WriteLock,
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
            forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                    let indices = spec_va2index(target_range.view().spec_index(j));
                    &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                    &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                    &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(target_range.view().spec_index(j))
                },
            thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(target_thread)) >= 3 * target_range.len,
            old(krnl).ctn_mp.spec_index(target_container).view_rodata().view().allc_ptr_4k == target_allocator,
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
            krnl.cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
            held_locks_order_below(krnl, lctx, ALLOCATOR_CACHE_4K_MAJOR),
            krnl.ctn_mp.dom().contains(target_container),
            krnl.ctn_mp.spec_index(target_container).view_rodata() == old(krnl).ctn_mp.spec_index(target_container).view_rodata(),
            krnl.allc_4k_mp.dom().contains(target_allocator),
            krnl.prc_mp.dom().contains(target_process),
            krnl.prc_mp.spec_index(target_process).view_rodata().view().owning_ctn == target_container,
            krnl.prc_mp.spec_index(target_process).view_rodata().view().pt_ptr == target_pagetable,
            held_endpoints_unchanged(old(krnl).edp_mp, krnl.edp_mp, old(lctx)),
            held_threads_unchanged_except(old(krnl).thrd_mp, krnl.thrd_mp, old(lctx), set![target_thread, current_thrd_ptr]),
            krnl.thrd_mp.dom().contains(current_thrd_ptr),
            krnl.thrd_mp.spec_index(current_thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
            current_thrd_ptr != target_thread ==> krnl.thrd_mp.spec_index(current_thrd_ptr).view() == (Thread { syscall_progress: krnl.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(current_thrd_ptr).view() }),
            krnl.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0,
                directory: krnl.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_directory, origin: Share4kOrigin::IpcPages { peer: peer_thrd_ptr } }),
            krnl.thrd_mp.dom().contains(peer_thrd_ptr),
            krnl.thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if source_thread == current_thrd_ptr { IpcWait::Receive } else { IpcWait::Send } }),
            held_pagetables_unchanged_except(old(krnl).pt_mp, krnl.pt_mp, old(lctx), set![target_pagetable]),
            forall|w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, w))]
                old(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, w)) ==> {
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).window_view(w) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_view(w)
                    &&& forall|v: VAddr|
                        #![trigger whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_4k().dom().contains(v)]
                        #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(v)]
                        spec_v2l4index(v) == spec_v2l4index(w.va) && spec_v2l3index(v) == spec_v2l3index(w.va) && spec_v2l2index(v) == spec_v2l2index(w.va) ==> {
                            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_4k().dom().contains(v) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(v)
                            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(v)
                                ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_4k().spec_index(v) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(v)
                        }
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_2m().dom().contains(w.va) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_2m().dom().contains(w.va)
                    &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_2m().dom().contains(w.va)
                        ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_2m().spec_index(w.va) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_2m().spec_index(w.va)
                },
            krnl.thrd_mp.spec_index(target_thread).being_killed() == old(krnl).thrd_mp.spec_index(target_thread).being_killed(),
            !thread_is_dangling(krnl.thrd_mp.spec_index(target_thread)),
            !krnl.thrd_mp.spec_index(target_thread).view().exited.view(),
            krnl.thrd_mp.spec_index(target_thread).view().owning_ctn == old(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn,
            krnl.thrd_mp.spec_index(target_thread).view().owning_prc == old(krnl).thrd_mp.spec_index(target_thread).view().owning_prc,
            krnl.thrd_mp.spec_index(target_thread).view().prc_pt_ptr == old(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr,
            krnl.thrd_mp.spec_index(target_thread).view().state == old(krnl).thrd_mp.spec_index(target_thread).view().state,
            krnl.thrd_mp.spec_index(target_thread).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(target_thread).view().edp_descriptors.view(),
            krnl.thrd_mp.spec_index(target_thread).view().upper_ctn_seq == old(krnl).thrd_mp.spec_index(target_thread).view().upper_ctn_seq,
            current_thrd_ptr != target_thread ==> krnl.thrd_mp.spec_index(target_thread).view().syscall_progress.view() == old(krnl).thrd_mp.spec_index(target_thread).view().syscall_progress.view(),
            krnl.thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
            krnl.thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
            krnl.thrd_mp.spec_index(target_thread).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(target_thread).view().quota_4k - 3 * i <= krnl.thrd_mp.spec_index(target_thread).view().quota_4k,
            current_thread_lock_perm.token() == krnl.thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
            peer_thread_lock_perm.token() == krnl.thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
            krnl.pt_mp.dom().contains(target_pagetable),
            krnl.pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
            target_pagetable_lock_perm.token() == krnl.pt_mp.spec_index(target_pagetable).locking_thread()->Write_lock_id,
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).wf(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).kernel_l4_end() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).mapping_4k() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).mapping_2m() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_2m(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).mapping_1g() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_1g(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).lower.window_stale_cpus == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus,
            krnl.pt_mp.spec_index(target_pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).lower.hidden_l1_tables_in_locked_windows(),
            krnl.pt_mp.spec_index(target_pagetable).view().higher.no_hidden_user_l4_l3_entries(),
            target_range.len == range_len,
            i <= range_len,
            start_indices == spec_va2index(target_range.start),
            end_indices == spec_va2index(target_range.view()[range_len - 1]),
            forall|p: RwLockPageTableRoot, w: WindowVa|
                #![trigger lctx.pagetable_window_lock_map().dom().contains((p, w))]
                #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
                p != target_pagetable ==> lctx.pagetable_window_lock_map().dom().contains((p, w)) == old(lctx).pagetable_window_lock_map().dom().contains((p, w)),
            forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
                old(lctx).pagetable_window_lock_map().dom().contains((p, w))
                    ==> lctx.pagetable_window_lock_map().dom().contains((p, w)) && lctx.pagetable_window_lock_map().index((p, w)) == old(lctx).pagetable_window_lock_map().index((p, w)),
            forall|w: WindowVa| #![trigger lctx.pagetable_window_lock_map().dom().contains((target_pagetable, w))]
                lctx.pagetable_window_lock_map().dom().contains((target_pagetable, w))
                    == (va_range_2m_windows(*target_range).contains(w) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some),
            forall|w: WindowVa|
                #![trigger lctx.pagetable_window_lock_map().dom().contains((target_pagetable, w))]
                #![trigger va_range_2m_windows(*target_range).contains(w)]
                lctx.pagetable_window_lock_map().dom().contains((target_pagetable, w)) ==> {
                &&& window_perms.dom().contains(w)
                &&& window_perms.index(w).state() is WriteLock
                &&& window_perms.index(w).thread_id() == lctx.thread_id()
                &&& typed_lock_map_contains_mode(lctx.pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: window_perms.index(w).thread_id(), lock_id: window_perms.index(w).token() })
                &&& !whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
            forall|w: WindowVa| #![trigger window_perms.dom().contains(w)]
                window_perms.dom().contains(w) ==> lctx.pagetable_window_lock_map().dom().contains((target_pagetable, w)),
            forall|j: int| #![trigger window_of(target_range.view().spec_index(j))] 0 <= j < i ==> {
                let va = target_range.view().spec_index(j);
                &&& pei_valid(spec_v2l4index(va)) && pei_valid(spec_v2l3index(va)) && pei_valid(spec_v2l2index(va))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_v2l4index(va)
                &&& lctx.pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
            },
        decreases range_len - i,
    {
        ipc_pages_fill_target_page(
            krnl, target_range, i, start_indices, end_indices, target_allocator, target_thread, target_process, target_container, cpu_id, target_pagetable,
            current_thrd_ptr, Ghost(old(steps).view().len() as int), Tracked(&mut *lctx), Tracked(&mut *steps),
            Tracked(if target_thread == current_thrd_ptr { current_thread_lock_perm } else { peer_thread_lock_perm }), Tracked(current_thread_lock_perm), Tracked(&target_pagetable_lock_perm),
            Tracked(&mut window_perms),
        );
        i = i + 1;
    }
    proof {
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); thread_objects_wf_at(krnl.thrd_mp, peer_thrd_ptr);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, source_thread); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, target_thread);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, source_process); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, target_process);
        va_range_2m_windows_contains_window_of_first_n_pages(*source_range, source_range.len as int);
        container_thread_wf_uppertree_at(old(krnl).ctn_mp, old(krnl).thrd_mp, target_thread); container_thread_wf_uppertree_at(krnl.ctn_mp, krnl.thrd_mp, target_thread);
        container_uppertree_seq_wf_implies_ancestors_in_dom(krnl.rt_ctn, krnl.ctn_mp, target_container);
    }
    let Tracked(read_perm) = ipc_pages_downgrade_target(
        krnl, source_range, target_range, source_thread, target_thread, cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, peer_thrd_ptr, source_process,
        source_container, source_pagetable, target_process, target_container, target_pagetable, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(current_thread_lock_perm),
        Tracked(peer_thread_lock_perm), Tracked(source_pagetable_lock_perm), Tracked(target_pagetable_lock_perm), Ghost(source_windows), Ghost(window_perms),
        Ghost(old(steps).view().len() as int),
    );
    (Tracked(read_perm), Tracked(window_perms))
}

/// Downgrades the filled target page table of a pages rendezvous from write to read and records the downgrade step; the held
/// source table and every held window keep their state, and the target windows now satisfy the read-mode window facts.
fn ipc_pages_downgrade_target(
    krnl: &mut KernelK, source_range: &VaRange4k, target_range: &VaRange4k, source_thread: RwLockThreadPtr, target_thread: RwLockThreadPtr,
    cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, peer_thrd_ptr: RwLockThreadPtr,
    source_process: RwLockProcessPtr, source_container: RwLockContainerPtr, source_pagetable: RwLockPageTableRoot, target_process: RwLockProcessPtr,
    target_container: RwLockContainerPtr, target_pagetable: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>,
    Tracked(current_thread_lock_perm): Tracked<&LockPerm>, Tracked(peer_thread_lock_perm): Tracked<&LockPerm>,
    Tracked(source_pagetable_lock_perm): Tracked<&LockPerm>, Tracked(target_pagetable_lock_perm): Tracked<LockPerm>, Ghost(source_windows): Ghost<Map<WindowVa, LockPerm>>,
    Ghost(target_windows): Ghost<Map<WindowVa, LockPerm>>, Ghost(start): Ghost<int>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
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
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        current_thrd_ptr != peer_thrd_ptr,
        source_thread == current_thrd_ptr && target_thread == peer_thrd_ptr || source_thread == peer_thrd_ptr && target_thread == current_thrd_ptr,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0,
            directory: old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_directory, origin: Share4kOrigin::IpcPages { peer: peer_thrd_ptr } }),
        old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if source_thread == current_thrd_ptr { IpcWait::Receive } else { IpcWait::Send } }),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        old(krnl).edp_mp.dom().contains(edp_ptr),
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(source_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(source_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(source_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(source_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(source_thread).view().owning_prc == source_process,
        old(krnl).thrd_mp.spec_index(source_thread).view().owning_ctn == source_container,
        old(krnl).thrd_mp.spec_index(source_thread).view().prc_pt_ptr == source_pagetable,
        !old(krnl).thrd_mp.spec_index(target_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(target_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process,
        old(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn == target_container,
        old(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable,
        source_process != target_process,
        old(krnl).prc_mp.dom().contains(source_process),
        old(krnl).prc_mp.dom().contains(target_process),
        !old(krnl).prc_mp.spec_index(source_process).view().zombie,
        !old(krnl).prc_mp.spec_index(target_process).view().zombie,
        old(krnl).prc_mp.spec_index(source_process).view().pt_ptr == source_pagetable,
        old(krnl).prc_mp.spec_index(target_process).view().pt_ptr == target_pagetable,
        source_pagetable != target_pagetable,
        old(krnl).pt_mp.dom().contains(source_pagetable),
        old(krnl).pt_mp.dom().contains(target_pagetable),
        old(krnl).pt_mp.spec_index(source_pagetable).view().higher.prc_ptr == source_process,
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_range.wf(),
        target_range.wf(),
        source_range.len == target_range.len,
        source_range.len > 0,
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Write),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        target_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        target_pagetable_lock_perm.state() is WriteLock,
        target_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(target_pagetable).locking_thread()->Write_lock_id,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).leaves_present(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.hidden_l1_tables_in_locked_windows(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && target_windows.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> target_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger target_windows.dom().contains(w)] target_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& target_windows.index(w).state() is WriteLock
                &&& target_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: target_windows.index(w).thread_id(), lock_id: target_windows.index(w).token() })
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& old(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(old(krnl), source_pagetable, target_container, source_range),
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(target_range.view().spec_index(j))
            },
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& old(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
            },
        0 <= start <= old(steps).view().len(),
        forall|j: int| #![trigger old(steps).view()[j]] start <= j < old(steps).view().len()
            ==> share_4k_middle_step(old(steps).view()[j], cpu_id) || ipc_pages_downgrade_step_pre(old(steps).view()[j].old_u, cpu_id) && ipc_pages_downgrade_step(old(steps).view()[j].old_u, old(steps).view()[j].new_u, cpu_id),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 1,
        forall|j: int| #![trigger final(steps).view()[j]] 0 <= j < old(steps).view().len() ==> final(steps).view()[j] == old(steps).view()[j],
        forall|j: int| #![trigger final(steps).view()[j]] start <= j < final(steps).view().len()
            ==> share_4k_middle_step(final(steps).view()[j], cpu_id) || ipc_pages_downgrade_step_pre(final(steps).view()[j].old_u, cpu_id) && ipc_pages_downgrade_step(final(steps).view()[j].old_u, final(steps).view()[j].new_u, cpu_id),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        final(lctx).container_lock_map().dom().is_empty(),
        final(lctx).process_lock_map().dom().is_empty(),
        final(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        final(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_counter_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).iommu_root_table_lock_map().dom().is_empty(),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        final(lctx).pcid_needflush_lock_map().dom().is_empty(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == final(lctx).cpu_id(),
        current_thrd_ptr != peer_thrd_ptr,
        source_thread == current_thrd_ptr && target_thread == peer_thrd_ptr || source_thread == peer_thrd_ptr && target_thread == current_thrd_ptr,
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == final(lctx).thread_id(),
        current_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0,
            directory: final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_directory, origin: Share4kOrigin::IpcPages { peer: peer_thrd_ptr } }),
        final(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if source_thread == current_thrd_ptr { IpcWait::Receive } else { IpcWait::Send } }),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == final(lctx).thread_id(),
        peer_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        !final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        !final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        final(krnl).edp_mp.dom().contains(edp_ptr),
        typed_lock_map_contains_mode(final(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        !final(krnl).thrd_mp.spec_index(source_thread).being_killed(),
        final(krnl).thrd_mp.spec_index(source_thread).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(source_thread).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(source_thread).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(source_thread).view().owning_prc == source_process,
        final(krnl).thrd_mp.spec_index(source_thread).view().owning_ctn == source_container,
        final(krnl).thrd_mp.spec_index(source_thread).view().prc_pt_ptr == source_pagetable,
        !final(krnl).thrd_mp.spec_index(target_thread).being_killed(),
        final(krnl).thrd_mp.spec_index(target_thread).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process,
        final(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn == target_container,
        final(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable,
        source_process != target_process,
        final(krnl).prc_mp.dom().contains(source_process),
        final(krnl).prc_mp.dom().contains(target_process),
        !final(krnl).prc_mp.spec_index(source_process).view().zombie,
        !final(krnl).prc_mp.spec_index(target_process).view().zombie,
        final(krnl).prc_mp.spec_index(source_process).view().pt_ptr == source_pagetable,
        final(krnl).prc_mp.spec_index(target_process).view().pt_ptr == target_pagetable,
        source_pagetable != target_pagetable,
        final(krnl).pt_mp.dom().contains(source_pagetable),
        final(krnl).pt_mp.dom().contains(target_pagetable),
        final(krnl).pt_mp.spec_index(source_pagetable).view().higher.prc_ptr == source_process,
        final(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_range.wf(),
        target_range.wf(),
        source_range.len == target_range.len,
        source_range.len > 0,
        final(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == final(lctx).thread_id(),
        final(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        ret.view().thread_id() == final(lctx).thread_id(),
        !(ret.view().state() is WriteLock),
        ret.view().state() is ReadLock,
        final(krnl).pt_mp.spec_index(target_pagetable).read_lock_perm_match(&ret.view()),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && target_windows.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> target_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == final(lctx).thread_id()
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger target_windows.dom().contains(w)] target_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& target_windows.index(w).state() is WriteLock
                &&& target_windows.index(w).thread_id() == final(lctx).thread_id()
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: target_windows.index(w).thread_id(), lock_id: target_windows.index(w).token() })
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& final(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(final(krnl), source_pagetable, target_container, source_range),
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(target_range.view().spec_index(j))
            },
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& final(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
            },
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view(),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_descriptors.view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        final(krnl).edp_mp.spec_index(edp_ptr) == old(krnl).edp_mp.spec_index(edp_ptr),
        final(krnl).ctn_mp.dom().contains(target_container),
        final(krnl).ctn_mp.spec_index(target_container).view_rodata() == old(krnl).ctn_mp.spec_index(target_container).view_rodata(),
{
    hide(Set::is_empty);
    let ghost pre_k = *krnl;
    let ghost before = steps.view();
    proof {
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, target_thread);
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
        krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_pagetable);
        ipc_pages_downgrade_step_pre_from_k(&*krnl, &*lctx, cpu_id, current_thrd_ptr, peer_thrd_ptr, source_thread, target_thread, source_process, target_process,
            source_pagetable, target_pagetable, *source_range, *target_range);
    }
    let Tracked(read_perm) = krnl.downgrade_pagetable(cpu_id, target_pagetable, Tracked(&mut *lctx), Tracked(target_pagetable_lock_perm));
    proof {
        let ghost downgraded_k = *krnl;
        kernel_pagetable_downgraded_implies_u_step(&pre_k, &*krnl, cpu_id, target_process, target_pagetable);
        ipc_pages_downgrade_step_from_u(kernel_k_to_kernel_u(pre_k), kernel_k_to_kernel_u(*krnl), cpu_id, target_process);
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
        ipc_pages_trace_downgrade_step(&*steps, before, start, kernel_k_to_kernel_u(pre_k), kernel_k_to_kernel_u(downgraded_k), cpu_id);
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); thread_objects_wf_at(krnl.thrd_mp, peer_thrd_ptr);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, source_thread); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, target_thread);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, source_process); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, target_process);
        container_thread_wf_uppertree_at(pre_k.ctn_mp, pre_k.thrd_mp, target_thread); container_thread_wf_uppertree_at(krnl.ctn_mp, krnl.thrd_mp, target_thread);
        container_uppertree_seq_wf_implies_ancestors_in_dom(krnl.rt_ctn, krnl.ctn_mp, target_container);
        va_range_2m_windows_contains_window_of_first_n_pages(*source_range, source_range.len as int);
        va_range_2m_windows_contains_window_of_first_n_pages(*target_range, target_range.len as int);
    }
    Tracked(read_perm)
}

/// After a passed pages check: records the check step, which starts the share progress of the rendezvous on the current thread; both
/// tables, the target table's windows `target_windows`, and the locks stay as they are.
#[inline(always)]
fn ipc_pages_record_check_step(
    krnl: &mut KernelK, source_range: &VaRange4k, target_range: &VaRange4k, source_thread: RwLockThreadPtr, target_thread: RwLockThreadPtr,
    cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, peer_thrd_ptr: RwLockThreadPtr,
    source_process: RwLockProcessPtr, source_container: RwLockContainerPtr, source_pagetable: RwLockPageTableRoot, target_process: RwLockProcessPtr,
    target_container: RwLockContainerPtr, target_pagetable: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>,
    Tracked(current_thread_lock_perm): Tracked<&LockPerm>, Tracked(peer_thread_lock_perm): Tracked<&LockPerm>,
    fill: bool, Tracked(source_pagetable_lock_perm): Tracked<&LockPerm>, Tracked(target_pagetable_lock_perm): Tracked<&LockPerm>,
    Ghost(source_windows): Ghost<Map<WindowVa, LockPerm>>, Ghost(target_windows): Ghost<Map<WindowVa, LockPerm>>, Ghost(channel_index): Ghost<EndpointIdx>,
)
    requires
        old(krnl).inv(),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        ipc_pages_check_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id) is Success,
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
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
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        current_thrd_ptr != peer_thrd_ptr,
        source_thread == current_thrd_ptr && target_thread == peer_thrd_ptr || source_thread == peer_thrd_ptr && target_thread == current_thrd_ptr,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()
            == Some(SyscallProgress::IpcPages { source_range: *source_range, target_range: *target_range, peer: peer_thrd_ptr, phase: if fill { IpcPagesPhase::Fill } else { IpcPagesPhase::Read }, result: None }),
        old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if source_thread == current_thrd_ptr { IpcWait::Receive } else { IpcWait::Send } }),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        edp_idx_valid(channel_index),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[channel_index as int] == Some(edp_ptr),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        old(krnl).edp_mp.dom().contains(edp_ptr),
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(source_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(source_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(source_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(source_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(source_thread).view().owning_prc == source_process,
        old(krnl).thrd_mp.spec_index(source_thread).view().owning_ctn == source_container,
        old(krnl).thrd_mp.spec_index(source_thread).view().prc_pt_ptr == source_pagetable,
        !old(krnl).thrd_mp.spec_index(target_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(target_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process,
        old(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn == target_container,
        old(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable,
        source_process != target_process,
        old(krnl).prc_mp.dom().contains(source_process),
        old(krnl).prc_mp.dom().contains(target_process),
        !old(krnl).prc_mp.spec_index(source_process).view().zombie,
        !old(krnl).prc_mp.spec_index(target_process).view().zombie,
        old(krnl).prc_mp.spec_index(source_process).view().pt_ptr == source_pagetable,
        old(krnl).prc_mp.spec_index(target_process).view().pt_ptr == target_pagetable,
        source_pagetable != target_pagetable,
        old(krnl).pt_mp.dom().contains(source_pagetable),
        old(krnl).pt_mp.dom().contains(target_pagetable),
        old(krnl).pt_mp.spec_index(source_pagetable).view().higher.prc_ptr == source_process,
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_range.wf(),
        target_range.wf(),
        source_range.len == target_range.len,
        source_range.len > 0,
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, if fill { TypedLockMode::Write } else { TypedLockMode::Read }),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        target_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        (target_pagetable_lock_perm.state() is WriteLock) == fill,
        fill ==> target_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(target_pagetable).locking_thread()->Write_lock_id,
        !fill ==> target_pagetable_lock_perm.state() is ReadLock,
        !fill ==> old(krnl).pt_mp.spec_index(target_pagetable).read_lock_perm_match(&target_pagetable_lock_perm),
        fill ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).leaves_present(),
        fill ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.hidden_l1_tables_in_locked_windows(),
        fill ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        fill ==> old(krnl).pt_mp.spec_index(target_pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        fill ==> old(krnl).pt_mp.spec_index(target_pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && target_windows.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> target_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger target_windows.dom().contains(w)] target_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& target_windows.index(w).state() is WriteLock
                &&& target_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: target_windows.index(w).thread_id(), lock_id: target_windows.index(w).token() })
                &&& !fill ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w)
                &&& !fill ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        !fill ==> forall|j: int| #![trigger window_of(target_range.view().spec_index(j))] 0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& old(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& old(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(old(krnl), source_pagetable, target_container, source_range),
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(target_range.view().spec_index(j))
            },
        thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(target_thread)) >= 3 * target_range.len,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        final(steps).view().len() == old(steps).view().len() + 1,
        ipc_pages_check_result(final(steps).view()[old(steps).view().len() as int].old_u, cpu_id) is Success,
        ipc_pages_check_step_pre(final(steps).view()[old(steps).view().len() as int].old_u, cpu_id, channel_index),
        ipc_pages_check_step(final(steps).view()[old(steps).view().len() as int].old_u, final(steps).view()[old(steps).view().len() as int].new_u, cpu_id),
        forall|j: int| #![trigger final(steps).view()[j]] 0 <= j < old(steps).view().len() ==> final(steps).view()[j] == old(steps).view()[j],
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        final(lctx).container_lock_map().dom().is_empty(),
        final(lctx).process_lock_map().dom().is_empty(),
        final(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        final(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_counter_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).iommu_root_table_lock_map().dom().is_empty(),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        final(lctx).pcid_needflush_lock_map().dom().is_empty(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == final(lctx).cpu_id(),
        current_thrd_ptr != peer_thrd_ptr,
        source_thread == current_thrd_ptr && target_thread == peer_thrd_ptr || source_thread == peer_thrd_ptr && target_thread == current_thrd_ptr,
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == final(lctx).thread_id(),
        current_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0,
            directory: Map4kDirectory::None, origin: Share4kOrigin::IpcPages { peer: peer_thrd_ptr } }),
        final(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if source_thread == current_thrd_ptr { IpcWait::Receive } else { IpcWait::Send } }),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == final(lctx).thread_id(),
        peer_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[channel_index as int] == Some(edp_ptr),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        !final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        !final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        final(krnl).edp_mp.dom().contains(edp_ptr),
        typed_lock_map_contains_mode(final(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        !final(krnl).thrd_mp.spec_index(source_thread).being_killed(),
        final(krnl).thrd_mp.spec_index(source_thread).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(source_thread).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(source_thread).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(source_thread).view().owning_prc == source_process,
        final(krnl).thrd_mp.spec_index(source_thread).view().owning_ctn == source_container,
        final(krnl).thrd_mp.spec_index(source_thread).view().prc_pt_ptr == source_pagetable,
        !final(krnl).thrd_mp.spec_index(target_thread).being_killed(),
        final(krnl).thrd_mp.spec_index(target_thread).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process,
        final(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn == target_container,
        final(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable,
        source_process != target_process,
        final(krnl).prc_mp.dom().contains(source_process),
        final(krnl).prc_mp.dom().contains(target_process),
        !final(krnl).prc_mp.spec_index(source_process).view().zombie,
        !final(krnl).prc_mp.spec_index(target_process).view().zombie,
        final(krnl).prc_mp.spec_index(source_process).view().pt_ptr == source_pagetable,
        final(krnl).prc_mp.spec_index(target_process).view().pt_ptr == target_pagetable,
        source_pagetable != target_pagetable,
        final(krnl).pt_mp.dom().contains(source_pagetable),
        final(krnl).pt_mp.dom().contains(target_pagetable),
        final(krnl).pt_mp.spec_index(source_pagetable).view().higher.prc_ptr == source_process,
        final(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_range.wf(),
        target_range.wf(),
        source_range.len == target_range.len,
        source_range.len > 0,
        final(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), target_pagetable, if fill { TypedLockMode::Write } else { TypedLockMode::Read }),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == final(lctx).thread_id(),
        final(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        fill ==> target_pagetable_lock_perm.token() == final(krnl).pt_mp.spec_index(target_pagetable).locking_thread()->Write_lock_id,
        !fill ==> final(krnl).pt_mp.spec_index(target_pagetable).read_lock_perm_match(&target_pagetable_lock_perm),
        fill ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).leaves_present(),
        fill ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.hidden_l1_tables_in_locked_windows(),
        fill ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        fill ==> final(krnl).pt_mp.spec_index(target_pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        fill ==> final(krnl).pt_mp.spec_index(target_pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && target_windows.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> target_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == final(lctx).thread_id()
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger target_windows.dom().contains(w)] target_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& target_windows.index(w).state() is WriteLock
                &&& target_windows.index(w).thread_id() == final(lctx).thread_id()
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: target_windows.index(w).thread_id(), lock_id: target_windows.index(w).token() })
                &&& !fill ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w)
                &&& !fill ==> !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& final(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(final(krnl), source_pagetable, target_container, source_range),
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(target_range.view().spec_index(j))
            },
        !fill ==> forall|j: int| #![trigger window_of(target_range.view().spec_index(j))] 0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& final(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
            },
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view(),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_descriptors.view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        final(krnl).edp_mp.spec_index(edp_ptr) == old(krnl).edp_mp.spec_index(edp_ptr),
        final(krnl).ctn_mp.dom().contains(target_container),
        final(krnl).ctn_mp.spec_index(target_container).view_rodata() == old(krnl).ctn_mp.spec_index(target_container).view_rodata(),
        final(krnl).prc_mp.spec_index(target_process).view_rodata().view().owning_ctn == target_container,
        final(krnl).prc_mp.spec_index(target_process).view_rodata().view().pt_ptr == target_pagetable,
        !thread_is_dangling(final(krnl).thrd_mp.spec_index(target_thread)),
        thread_effective_quota_4k(final(krnl).thrd_mp.spec_index(target_thread)) >= 3 * target_range.len,
{
    hide(Set::is_empty);
    let ghost phase = if fill { IpcPagesPhase::Fill } else { IpcPagesPhase::Read };
    let ghost check_pre_k = *krnl;
    proof {
        ipc_pages_check_step_pre_from_k(&*krnl, &*lctx, cpu_id, current_thrd_ptr, peer_thrd_ptr, edp_ptr, channel_index, source_thread, target_thread, source_process, target_process,
            source_pagetable, target_pagetable, phase);
    }
    krnl.set_thread_syscall_progress(current_thrd_ptr, Ghost(Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0, directory: Map4kDirectory::None, origin: Share4kOrigin::IpcPages { peer: peer_thrd_ptr } })), Tracked(&*lctx),
        Tracked(current_thread_lock_perm));
    proof {
        assert(ipc_pages_check_step(kernel_k_to_kernel_u(check_pre_k), kernel_k_to_kernel_u(*krnl), cpu_id)) by {
            ipc_pages_passed_check_step_from_k(&check_pre_k, &*krnl, cpu_id, current_thrd_ptr, *source_range, *target_range, peer_thrd_ptr, phase);
        };
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, current_thrd_ptr);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, source_thread); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, target_thread);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, source_process); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, target_process);
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, target_thread);
        process_pagetable_wf_pagetable_at(krnl.prc_mp, krnl.pt_mp, target_pagetable);
        va_range_2m_windows_contains_window_of_first_n_pages(*source_range, source_range.len as int);
        va_range_2m_windows_contains_window_of_first_n_pages(*target_range, target_range.len as int);
        assert(share_mapping_4k_range_owner_compatible(&*krnl, source_pagetable, target_container, source_range)) by {
            container_thread_wf_uppertree_at(check_pre_k.ctn_mp, check_pre_k.thrd_mp, target_thread); container_thread_wf_uppertree_at(krnl.ctn_mp, krnl.thrd_mp, target_thread);
            container_uppertree_seq_wf_implies_ancestors_in_dom(krnl.rt_ctn, krnl.ctn_mp, target_container);
        };
    }
}

/// After a passed pages check: records the check step, reads the target container's 4K allocator, and when the target page table was
/// write-locked for filling builds the missing target directories and downgrades it, leaving both tables read-held with every target
/// page's L2 entry present.
pub(super) fn ipc_pages_prepare_target(
    krnl: &mut KernelK, source_range: &VaRange4k, target_range: &VaRange4k, source_thread: RwLockThreadPtr, target_thread: RwLockThreadPtr,
    cpu_id: CpuId, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, peer_thrd_ptr: RwLockThreadPtr,
    source_process: RwLockProcessPtr, source_container: RwLockContainerPtr, source_pagetable: RwLockPageTableRoot, target_process: RwLockProcessPtr,
    target_container: RwLockContainerPtr, target_pagetable: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>,
    Tracked(current_thread_lock_perm): Tracked<&LockPerm>, Tracked(peer_thread_lock_perm): Tracked<&LockPerm>,
    fill: bool, Tracked(source_pagetable_lock_perm): Tracked<&LockPerm>, Tracked(target_pagetable_lock_perm): Tracked<LockPerm>,
    Ghost(source_windows): Ghost<Map<WindowVa, LockPerm>>, Tracked(target_windows): Tracked<Map<WindowVa, LockPerm>>, Ghost(channel_index): Ghost<EndpointIdx>,
) -> (ret: (usize, Tracked<LockPerm>, Tracked<Map<WindowVa, LockPerm>>))
    requires
        old(krnl).inv(),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        ipc_pages_check_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id) is Success,
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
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
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        current_thrd_ptr != peer_thrd_ptr,
        source_thread == current_thrd_ptr && target_thread == peer_thrd_ptr || source_thread == peer_thrd_ptr && target_thread == current_thrd_ptr,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()
            == Some(SyscallProgress::IpcPages { source_range: *source_range, target_range: *target_range, peer: peer_thrd_ptr, phase: if fill { IpcPagesPhase::Fill } else { IpcPagesPhase::Read }, result: None }),
        old(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if source_thread == current_thrd_ptr { IpcWait::Receive } else { IpcWait::Send } }),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        peer_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        edp_idx_valid(channel_index),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[channel_index as int] == Some(edp_ptr),
        old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        !old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        old(krnl).edp_mp.dom().contains(edp_ptr),
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(source_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(source_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(source_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(source_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(source_thread).view().owning_prc == source_process,
        old(krnl).thrd_mp.spec_index(source_thread).view().owning_ctn == source_container,
        old(krnl).thrd_mp.spec_index(source_thread).view().prc_pt_ptr == source_pagetable,
        !old(krnl).thrd_mp.spec_index(target_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(target_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process,
        old(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn == target_container,
        old(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable,
        source_process != target_process,
        old(krnl).prc_mp.dom().contains(source_process),
        old(krnl).prc_mp.dom().contains(target_process),
        !old(krnl).prc_mp.spec_index(source_process).view().zombie,
        !old(krnl).prc_mp.spec_index(target_process).view().zombie,
        old(krnl).prc_mp.spec_index(source_process).view().pt_ptr == source_pagetable,
        old(krnl).prc_mp.spec_index(target_process).view().pt_ptr == target_pagetable,
        source_pagetable != target_pagetable,
        old(krnl).pt_mp.dom().contains(source_pagetable),
        old(krnl).pt_mp.dom().contains(target_pagetable),
        old(krnl).pt_mp.spec_index(source_pagetable).view().higher.prc_ptr == source_process,
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_range.wf(),
        target_range.wf(),
        source_range.len == target_range.len,
        source_range.len > 0,
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, if fill { TypedLockMode::Write } else { TypedLockMode::Read }),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        target_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        (target_pagetable_lock_perm.state() is WriteLock) == fill,
        fill ==> target_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(target_pagetable).locking_thread()->Write_lock_id,
        !fill ==> target_pagetable_lock_perm.state() is ReadLock,
        !fill ==> old(krnl).pt_mp.spec_index(target_pagetable).read_lock_perm_match(&target_pagetable_lock_perm),
        fill ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).leaves_present(),
        fill ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.hidden_l1_tables_in_locked_windows(),
        fill ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        fill ==> old(krnl).pt_mp.spec_index(target_pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        fill ==> old(krnl).pt_mp.spec_index(target_pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && target_windows.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> target_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger target_windows.dom().contains(w)] target_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& target_windows.index(w).state() is WriteLock
                &&& target_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: target_windows.index(w).thread_id(), lock_id: target_windows.index(w).token() })
                &&& !fill ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w)
                &&& !fill ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        !fill ==> forall|j: int| #![trigger window_of(target_range.view().spec_index(j))] 0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& old(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& old(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(old(krnl), source_pagetable, target_container, source_range),
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(target_range.view().spec_index(j))
            },
        thread_effective_quota_4k(old(krnl).thrd_mp.spec_index(target_thread)) >= 3 * target_range.len,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        old(steps).view().len() + 1 <= final(steps).view().len() <= old(steps).view().len() + 3 * target_range.len + 2,
        ipc_pages_check_result(final(steps).view()[old(steps).view().len() as int].old_u, cpu_id) is Success,
        ipc_pages_check_step_pre(final(steps).view()[old(steps).view().len() as int].old_u, cpu_id, channel_index),
        ipc_pages_check_step(final(steps).view()[old(steps).view().len() as int].old_u, final(steps).view()[old(steps).view().len() as int].new_u, cpu_id),
        forall|j: int| #![trigger final(steps).view()[j]] 0 <= j < old(steps).view().len() ==> final(steps).view()[j] == old(steps).view()[j],
        forall|j: int| #![trigger final(steps).view()[j]] old(steps).view().len() < j < final(steps).view().len()
            ==> share_4k_middle_step(final(steps).view()[j], cpu_id) || ipc_pages_downgrade_step_pre(final(steps).view()[j].old_u, cpu_id) && ipc_pages_downgrade_step(final(steps).view()[j].old_u, final(steps).view()[j].new_u, cpu_id),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        final(lctx).container_lock_map().dom().is_empty(),
        final(lctx).process_lock_map().dom().is_empty(),
        final(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, peer_thrd_ptr],
        final(lctx).endpoint_lock_map().dom() =~= set![edp_ptr],
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_counter_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).iommu_root_table_lock_map().dom().is_empty(),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        final(lctx).pcid_needflush_lock_map().dom().is_empty(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == final(lctx).cpu_id(),
        current_thrd_ptr != peer_thrd_ptr,
        source_thread == current_thrd_ptr && target_thread == peer_thrd_ptr || source_thread == peer_thrd_ptr && target_thread == current_thrd_ptr,
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == final(lctx).thread_id(),
        current_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0,
            directory: final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_directory, origin: Share4kOrigin::IpcPages { peer: peer_thrd_ptr } }),
        final(krnl).thrd_mp.dom().contains(peer_thrd_ptr),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if source_thread == current_thrd_ptr { IpcWait::Receive } else { IpcWait::Send } }),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        peer_thread_lock_perm.state() is WriteLock,
        peer_thread_lock_perm.thread_id() == final(lctx).thread_id(),
        peer_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(peer_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view()[channel_index as int] == Some(edp_ptr),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress.view() is None,
        !final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        !final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().exited.view(),
        final(krnl).edp_mp.dom().contains(edp_ptr),
        typed_lock_map_contains_mode(final(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        !final(krnl).thrd_mp.spec_index(source_thread).being_killed(),
        final(krnl).thrd_mp.spec_index(source_thread).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(source_thread).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(source_thread).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(source_thread).view().owning_prc == source_process,
        final(krnl).thrd_mp.spec_index(source_thread).view().owning_ctn == source_container,
        final(krnl).thrd_mp.spec_index(source_thread).view().prc_pt_ptr == source_pagetable,
        !final(krnl).thrd_mp.spec_index(target_thread).being_killed(),
        final(krnl).thrd_mp.spec_index(target_thread).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(target_thread).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(target_thread).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(target_thread).view().owning_prc == target_process,
        final(krnl).thrd_mp.spec_index(target_thread).view().owning_ctn == target_container,
        final(krnl).thrd_mp.spec_index(target_thread).view().prc_pt_ptr == target_pagetable,
        source_process != target_process,
        final(krnl).prc_mp.dom().contains(source_process),
        final(krnl).prc_mp.dom().contains(target_process),
        !final(krnl).prc_mp.spec_index(source_process).view().zombie,
        !final(krnl).prc_mp.spec_index(target_process).view().zombie,
        final(krnl).prc_mp.spec_index(source_process).view().pt_ptr == source_pagetable,
        final(krnl).prc_mp.spec_index(target_process).view().pt_ptr == target_pagetable,
        source_pagetable != target_pagetable,
        final(krnl).pt_mp.dom().contains(source_pagetable),
        final(krnl).pt_mp.dom().contains(target_pagetable),
        final(krnl).pt_mp.spec_index(source_pagetable).view().higher.prc_ptr == source_process,
        final(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == target_process,
        source_range.wf(),
        target_range.wf(),
        source_range.len == target_range.len,
        source_range.len > 0,
        final(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == final(lctx).thread_id(),
        final(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        ret.1.view().thread_id() == final(lctx).thread_id(),
        !(ret.1.view().state() is WriteLock),
        ret.1.view().state() is ReadLock,
        final(krnl).pt_mp.spec_index(target_pagetable).read_lock_perm_match(&ret.1.view()),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && ret.2.view().dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> ret.2.view().dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == final(lctx).thread_id()
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger ret.2.view().dom().contains(w)] ret.2.view().dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& ret.2.view().index(w).state() is WriteLock
                &&& ret.2.view().index(w).thread_id() == final(lctx).thread_id()
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: ret.2.view().index(w).thread_id(), lock_id: ret.2.view().index(w).token() })
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& final(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(final(krnl), source_pagetable, target_container, source_range),
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(target_range.view().spec_index(j))
            },
        forall|j: int|
            #![trigger final(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(target_range.view().spec_index(j))))]
            #![trigger target_range.view().spec_index(j)]
            0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& final(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
            },
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.view(),
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().state,
        final(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_descriptors.view() == old(krnl).thrd_mp.spec_index(peer_thrd_ptr).view().edp_descriptors.view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        final(krnl).edp_mp.spec_index(edp_ptr) == old(krnl).edp_mp.spec_index(edp_ptr),
        final(krnl).ctn_mp.dom().contains(target_container),
        final(krnl).ctn_mp.spec_index(target_container).view_rodata() == old(krnl).ctn_mp.spec_index(target_container).view_rodata(),
        ret.0 == final(krnl).ctn_mp.spec_index(target_container).view_rodata().view().allc_ptr_4k,
{
    hide(Set::is_empty);
    ipc_pages_record_check_step(krnl, source_range, target_range, source_thread, target_thread, cpu_id, prc_ptr, current_thrd_ptr, edp_ptr,
        peer_thrd_ptr, source_process, source_container, source_pagetable, target_process, target_container, target_pagetable, Tracked(&mut *lctx), Tracked(&mut *steps),
        Tracked(current_thread_lock_perm), Tracked(peer_thread_lock_perm), fill, Tracked(source_pagetable_lock_perm), Tracked(&target_pagetable_lock_perm), Ghost(source_windows),
        Ghost(target_windows), Ghost(channel_index));
    proof { container_objects_wf_at(krnl.ctn_mp, target_container); }
    let target_allocator = krnl.ctn_mp.borrow_rodata(target_container).borrow().allc_ptr_4k;
    proof {
        assert(krnl.allc_4k_mp.dom().contains(target_allocator)) by { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, target_container); };
        assert({
            &&& share_4k_objects_k(*krnl, cpu_id).source_thrd == source_thread && share_4k_objects_k(*krnl, cpu_id).quota_thrd == target_thread
            &&& share_4k_objects_k(*krnl, cpu_id).target == target_process && share_4k_objects_k(*krnl, cpu_id).target_ctn == target_container
            &&& share_4k_objects_k(*krnl, cpu_id).transfer_source is None
        }) by { reveal(share_4k_objects_k); };
    }
    let (Tracked(read_perm), Tracked(read_windows)) = if fill {
        ipc_pages_fill_target(
            krnl, source_range, target_range, source_thread, target_thread, cpu_id, prc_ptr, current_thrd_ptr, edp_ptr, peer_thrd_ptr, source_process,
            source_container, source_pagetable, target_process, target_container, target_pagetable, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(current_thread_lock_perm),
            Tracked(peer_thread_lock_perm), target_allocator, Tracked(source_pagetable_lock_perm), Tracked(target_pagetable_lock_perm), Ghost(source_windows), Tracked(target_windows),
        )
    } else {
        (Tracked(target_pagetable_lock_perm), Tracked(target_windows))
    };
    (target_allocator, Tracked(read_perm), Tracked(read_windows))
}
} // verus!
