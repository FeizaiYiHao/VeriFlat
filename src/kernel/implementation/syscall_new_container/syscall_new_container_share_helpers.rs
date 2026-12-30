// Module group: `syscall_new_container_share_helpers`, `syscall_new_container_child_table_release`, `syscall_new_container_cpu`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::attach_endpoint_reference_and_unlock::attach_endpoint_reference_and_unlock;
#[cfg(verus_keep_ghost)]
use super::syscall_new_container_cpu_spec::new_container_cpu_transfer_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::syscall_new_container_cpu_eof::new_container_cpu_transfer_eof;

// ---- syscall_new_container_share_helpers.rs ----
verus! {
/// Release phase of the child's root-thread creation: unlocks the child's and the parent's held windows of the range, the child
/// process, both page tables, the new thread's page, and the scheduler shard, clears the staging thread's progress, attaches the
/// initial endpoint to the scheduled new thread, and unlocks both threads, the parent process, both containers, and the cpu,
/// leaving no lock held.
pub(super) fn release_new_container_root_thread_locks_and_attach_endpoint(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr,
    parent_prc_ptr: RwLockProcessPtr, child_prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, new_thrd_ptr: RwLockThreadPtr,
    source_pagetable_ptr: RwLockPageTableRoot, child_pagetable_ptr: RwLockPageTableRoot, sched_ptr: RwLockSchedulerPtr, endpoint: Option<RwLockEndpointPtr>,
    Tracked(parent_process_lock_perm): Tracked<LockPerm>, Tracked(child_process_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<LockPerm>,
    Tracked(new_thread_lock_perm): Tracked<LockPerm>, Tracked(thread_page_lock_perm): Tracked<LockPerm>, Tracked(scheduler_lock_perm): Tracked<LockPerm>,
    Tracked(endpoint_lock_perm): Tracked<Option<LockPerm>>, Tracked(source_pagetable_lock_perm): Tracked<LockPerm>, Tracked(child_pagetable_lock_perm): Tracked<LockPerm>,
    source_range: &VaRange4k, Tracked(source_window_perms): Tracked<Map<WindowVa, LockPerm>>, Tracked(child_window_perms): Tracked<Map<WindowVa, LockPerm>>,
    Ghost(entry_k): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(new_thrd_ptr)],
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr, child_ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr, child_prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, new_thrd_ptr],
        endpoint is None ==> old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom() =~= set![(sched_ptr, cpu_id)],
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, child_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        parent_ctn_ptr != child_ctn_ptr,
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_ghost().owned_prcs.view().contains(parent_prc_ptr),
        old(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), child_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed(),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_ghost().owned_prcs.view().contains(child_prc_ptr),
        parent_prc_ptr != child_prc_ptr,
        old(krnl).prc_mp.dom().contains(parent_prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Zombie,
        parent_process_lock_perm.state() is WriteLock && parent_process_lock_perm.thread_id() == old(lctx).thread_id(),
        parent_process_lock_perm.token() == old(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(child_prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(child_prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().state.view() is Running,
        child_process_lock_perm.state() is WriteLock && child_process_lock_perm.thread_id() == old(lctx).thread_id(),
        child_process_lock_perm.token() == old(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread()->Write_lock_id,
        current_thrd_ptr != new_thrd_ptr,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state is RUNNING,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        progress_peer_of(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()) is None,
        current_thread_lock_perm.state() is WriteLock && current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(new_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), new_thrd_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).is_init(),
        !old(krnl).thrd_mp.spec_index(new_thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().state is SCHEDULED,
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().owning_ctn == child_ctn_ptr,
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.wf(),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.spec_index(0) is None,
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().exited.view(),
        new_thread_lock_perm.state() is WriteLock && new_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        new_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(new_thrd_ptr).locking_thread()->Write_lock_id,
        page_ptr_valid(new_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(new_thrd_ptr), TypedLockMode::Write),
        thread_page_lock_perm.state() is WriteLock && thread_page_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(new_thrd_ptr)).view().locking_thread()->Write_lock_id,
        old(krnl).sched_mp.dom().contains(sched_ptr),
        typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        scheduler_lock_perm.state() is WriteLock && scheduler_lock_perm.thread_id() == old(lctx).thread_id(),
        scheduler_lock_perm.token() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        source_pagetable_ptr != child_pagetable_ptr,
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock && source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.token()),
        old(krnl).pt_mp.dom().contains(child_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        child_pagetable_lock_perm.state() is WriteLock && child_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        child_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(child_pagetable_ptr).locking_thread()->Write_lock_id,
        source_range.wf(),
        source_range.len > 0,
        entry_k.pt_mp.dom().contains(source_pagetable_ptr),
        whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).wf(),
        entry_k.pt_mp.spec_index(source_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().dom().contains(source_range.view().spec_index(j))
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).is_io
        },
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger source_window_perms.dom().contains(w)] source_window_perms.dom().contains(w) ==> {
            &&& va_range_2m_windows(*source_range).contains(w)
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(entry_lctx.pagetable_window_lock_map(), (source_pagetable_ptr, w), TypedLockMode::Write)
            &&& source_window_perms.index(w).state() is WriteLock
            &&& source_window_perms.index(w).thread_id() == entry_lctx.thread_id()
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.l2_locking_thread(whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: source_window_perms.index(w).thread_id(), lock_id: source_window_perms.index(w).token() })
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_leaves_present(w)
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.window_stale_cpus.dom().contains((
                whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.l2_entry_hides_l1(whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
        },
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger entry_lctx.pagetable_window_lock_map().dom().contains((p, w))]
            entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable_ptr && source_window_perms.dom().contains(w)),
        held_pagetable_windows_unchanged(entry_k.pt_mp, entry_k.pt_lower.view(), old(krnl).pt_mp, old(krnl).pt_lower.view(), &entry_lctx),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).view() == entry_k.pt_mp.spec_index(source_pagetable_ptr).view(),
        entry_lctx.thread_id() == old(lctx).thread_id(),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) ==> entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) || (p == child_pagetable_ptr && child_window_perms.dom().contains(w)),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger entry_lctx.pagetable_window_lock_map().dom().contains((p, w))]
            entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) ==> old(lctx).pagetable_window_lock_map().dom().contains((p, w))
                && old(lctx).pagetable_window_lock_map().index((p, w)) == entry_lctx.pagetable_window_lock_map().index((p, w)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).leaves_present(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.no_hidden_user_l4_l3_entries(),
        forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_page_map(p).entry_lock(i).l1_table()]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_tables.dom().contains(p) && pei_valid(i) ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_entry_hides_l1(p, i),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> child_window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger child_window_perms.dom().contains(w)] child_window_perms.dom().contains(w) ==> {
            &&& va_range_2m_windows(*source_range).contains(w)
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (child_pagetable_ptr, w), TypedLockMode::Write)
            &&& child_window_perms.index(w).state() is WriteLock
            &&& child_window_perms.index(w).thread_id() == old(lctx).thread_id()
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: child_window_perms.index(w).thread_id(), lock_id: child_window_perms.index(w).token() })
        },
        endpoint is Some ==> {
            let edp_ptr = endpoint->Some_0;
            let owner = old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn;
            &&& old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr]
            &&& old(krnl).edp_mp.dom().contains(edp_ptr)
            &&& typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write)
            &&& owner == child_ctn_ptr || old(krnl).ctn_mp.spec_index(owner).view_ghost().subtree_set.view().contains(child_ctn_ptr)
            &&& endpoint_lock_perm is Some
            &&& endpoint_lock_perm->Some_0.state() is WriteLock && endpoint_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& endpoint_lock_perm->Some_0.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id
        },
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        new_container_holds_only_cpus_and_containers(*final(lctx)),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        *final(krnl) == (KernelK { ctn_mp: final(krnl).ctn_mp, prc_mp: final(krnl).prc_mp, pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, pg_arr: final(krnl).pg_arr, sched_mp: final(krnl).sched_mp,
            thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp, ..*old(krnl) }),
        forall|p: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(p)]
            old(krnl).ctn_mp.dom().contains(p) ==> {
                &&& final(krnl).ctn_mp.spec_index(p).locking_thread() == old(krnl).ctn_mp.spec_index(p).locking_thread()
                &&& final(krnl).ctn_mp.spec_index(p).write_owner_u() == old(krnl).ctn_mp.spec_index(p).write_owner_u()
            },
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)]
            old(krnl).prc_mp.dom().contains(p) ==> if p == child_prc_ptr || p == parent_prc_ptr { final(krnl).prc_mp.spec_index(p).locking_thread() is None }
                else { final(krnl).prc_mp.spec_index(p).locking_thread() == old(krnl).prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(p)]
            old(krnl).thrd_mp.dom().contains(p) ==> if p == current_thrd_ptr || p == new_thrd_ptr { final(krnl).thrd_mp.spec_index(p).locking_thread() is None }
                else { final(krnl).thrd_mp.spec_index(p).locking_thread() == old(krnl).thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(p)]
            old(krnl).edp_mp.dom().contains(p) ==> if endpoint == Some(p) { final(krnl).edp_mp.spec_index(p).locking_thread() is None } else { final(krnl).edp_mp.spec_index(p).locking_thread() == old(krnl).edp_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(p)]
            old(krnl).pt_mp.dom().contains(p) ==> if p == child_pagetable_ptr { final(krnl).pt_mp.spec_index(p).locking_thread() is None }
                else if p == source_pagetable_ptr {
                    final(krnl).pt_mp.spec_index(p).locking_thread() == if old(krnl).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id).dom().is_empty() { RwLockState::None }
                        else { RwLockState::Read { reader_mp: old(krnl).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id) } }
                }
                else { final(krnl).pt_mp.spec_index(p).locking_thread() == old(krnl).pt_mp.spec_index(p).locking_thread() },
        final(krnl).ctn_mp.dom() == old(krnl).ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)]
            old(krnl).ctn_mp.dom().contains(c) ==> {
                &&& final(krnl).ctn_mp.spec_index(c).view() == old(krnl).ctn_mp.spec_index(c).view()
                &&& final(krnl).ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
                &&& final(krnl).ctn_mp.spec_index(c).view_ghost() == old(krnl).ctn_mp.spec_index(c).view_ghost()
                &&& final(krnl).ctn_mp.spec_index(c).being_killed() == old(krnl).ctn_mp.spec_index(c).being_killed()
            },
        final(krnl).pt_mp.dom() == old(krnl).pt_mp.dom(),
        kernel_pagetable_nonlock_fields_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view()),
        final(krnl).pt_lower.view() =~= old(krnl).pt_lower.view().insert(source_pagetable_ptr, final(krnl).pt_lower.view().spec_index(source_pagetable_ptr)) .insert(child_pagetable_ptr, final(krnl).pt_lower.view().spec_index(child_pagetable_ptr)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks, *source_range),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks, *source_range),
        kernel_cpu_nonlock_fields_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr),
        kernel_process_nonlock_fields_unchanged(old(krnl).prc_mp, final(krnl).prc_mp),
        final(krnl).sched_mp.dom() == old(krnl).sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger scheduler_shards_of(final(krnl).sched_mp.spec_index(s))]
            old(krnl).sched_mp.dom().contains(s) ==> scheduler_shards_of(final(krnl).sched_mp.spec_index(s)) == scheduler_shards_of(old(krnl).sched_mp.spec_index(s)),
        final(krnl).thrd_mp.dom() == old(krnl).thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(t)]
            old(krnl).thrd_mp.dom().contains(t) ==> {
                &&& final(krnl).thrd_mp.spec_index(t).being_killed() == old(krnl).thrd_mp.spec_index(t).being_killed()
                &&& t != current_thrd_ptr && t != new_thrd_ptr ==> final(krnl).thrd_mp.spec_index(t).view() == old(krnl).thrd_mp.spec_index(t).view()
            },
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view() == (Thread { syscall_progress: final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(current_thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
        final(krnl).thrd_mp.spec_index(new_thrd_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(new_thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view() == if endpoint is Some {
            old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view().update(0, endpoint)
        } else { old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view() },
        final(krnl).edp_mp.dom() == old(krnl).edp_mp.dom(),
        endpoint is Some ==> final(krnl).edp_mp.dom().contains(endpoint->Some_0),
        forall|e: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(e)]
            old(krnl).edp_mp.dom().contains(e) ==> {
                let a = old(krnl).edp_mp.spec_index(e);
                let b = final(krnl).edp_mp.spec_index(e);
                &&& b.view().queue.view() == a.view().queue.view()
                &&& b.view().queue_state == a.view().queue_state
                &&& b.view().owning_thrds.view() == if endpoint == Some(e) { a.view().owning_thrds.view().insert((new_thrd_ptr, 0usize)) } else { a.view().owning_thrds.view() }
                &&& b.view().owning_ctn == a.view().owning_ctn
                &&& b.being_killed() == a.being_killed()
            },
{
    release_new_container_child_side_locks_and_attach_endpoint(
        krnl, Tracked(&mut *lctx), cpu_id, parent_prc_ptr, child_prc_ptr, current_thrd_ptr, new_thrd_ptr, source_pagetable_ptr, child_pagetable_ptr,
        sched_ptr, endpoint, Tracked(child_process_lock_perm), Tracked(&current_thread_lock_perm), Tracked(new_thread_lock_perm), Tracked(thread_page_lock_perm),
        Tracked(scheduler_lock_perm), Tracked(endpoint_lock_perm), Tracked(source_pagetable_lock_perm), Tracked(child_pagetable_lock_perm), source_range,
        Tracked(source_window_perms), Tracked(child_window_perms), Ghost(entry_k), Ghost(entry_lctx),
    );
    release_new_container_caller_side_locks(
        krnl, Tracked(&mut *lctx), cpu_id, parent_ctn_ptr, child_ctn_ptr, parent_prc_ptr, current_thrd_ptr, Tracked(parent_process_lock_perm), Tracked(current_thread_lock_perm),
    );
    proof { assert(kernel_process_nonlock_fields_unchanged(old(krnl).prc_mp, krnl.prc_mp)) by { broadcast use kernel_process_nonlock_fields_unchanged_transitive; }; }
}

/// Releases the child's and the parent's held windows of the range, the child process, both page tables, the new thread's page,
/// and the scheduler shard, clears the staging thread's progress, and attaches the initial endpoint to the scheduled new thread
/// before unlocking it.
fn release_new_container_child_side_locks_and_attach_endpoint(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, parent_prc_ptr: RwLockProcessPtr, child_prc_ptr: RwLockProcessPtr,
    current_thrd_ptr: RwLockThreadPtr, new_thrd_ptr: RwLockThreadPtr, source_pagetable_ptr: RwLockPageTableRoot, child_pagetable_ptr: RwLockPageTableRoot,
    sched_ptr: RwLockSchedulerPtr, endpoint: Option<RwLockEndpointPtr>, Tracked(child_process_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<&LockPerm>,
    Tracked(new_thread_lock_perm): Tracked<LockPerm>, Tracked(thread_page_lock_perm): Tracked<LockPerm>, Tracked(scheduler_lock_perm): Tracked<LockPerm>,
    Tracked(endpoint_lock_perm): Tracked<Option<LockPerm>>, Tracked(source_pagetable_lock_perm): Tracked<LockPerm>, Tracked(child_pagetable_lock_perm): Tracked<LockPerm>,
    source_range: &VaRange4k, Tracked(source_window_perms): Tracked<Map<WindowVa, LockPerm>>, Tracked(child_window_perms): Tracked<Map<WindowVa, LockPerm>>,
    Ghost(entry_k): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(new_thrd_ptr)],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr, child_prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr, new_thrd_ptr],
        endpoint is None ==> old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom() =~= set![(sched_ptr, cpu_id)],
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, child_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        parent_prc_ptr != child_prc_ptr,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).being_killed(),
        old(krnl).prc_mp.dom().contains(child_prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(child_prc_ptr).being_killed(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) && old(krnl).ctn_mp.spec_index(c).killer_info() is Some
            ==> old(krnl).ctn_mp.spec_index(c).killer_info()->Some_0.prc_ptr != child_prc_ptr,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().state.view() is Running,
        child_process_lock_perm.state() is WriteLock && child_process_lock_perm.thread_id() == old(lctx).thread_id(),
        child_process_lock_perm.token() == old(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread()->Write_lock_id,
        current_thrd_ptr != new_thrd_ptr,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state is RUNNING,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        progress_peer_of(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()) is None,
        current_thread_lock_perm.state() is WriteLock && current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(new_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), new_thrd_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).is_init(),
        !old(krnl).thrd_mp.spec_index(new_thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().state is SCHEDULED,
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.wf(),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.spec_index(0) is None,
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().exited.view(),
        new_thread_lock_perm.state() is WriteLock && new_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        new_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(new_thrd_ptr).locking_thread()->Write_lock_id,
        page_ptr_valid(new_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(new_thrd_ptr), TypedLockMode::Write),
        thread_page_lock_perm.state() is WriteLock && thread_page_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(new_thrd_ptr)).view().locking_thread()->Write_lock_id,
        old(krnl).sched_mp.dom().contains(sched_ptr),
        typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        scheduler_lock_perm.state() is WriteLock && scheduler_lock_perm.thread_id() == old(lctx).thread_id(),
        scheduler_lock_perm.token() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        source_pagetable_ptr != child_pagetable_ptr,
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock && source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.token()),
        old(krnl).pt_mp.dom().contains(child_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        child_pagetable_lock_perm.state() is WriteLock && child_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        child_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(child_pagetable_ptr).locking_thread()->Write_lock_id,
        source_range.wf(),
        source_range.len > 0,
        entry_k.pt_mp.dom().contains(source_pagetable_ptr),
        whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).wf(),
        entry_k.pt_mp.spec_index(source_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().dom().contains(source_range.view().spec_index(j))
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).is_io
        },
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger source_window_perms.dom().contains(w)] source_window_perms.dom().contains(w) ==> {
            &&& va_range_2m_windows(*source_range).contains(w)
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(entry_lctx.pagetable_window_lock_map(), (source_pagetable_ptr, w), TypedLockMode::Write)
            &&& source_window_perms.index(w).state() is WriteLock
            &&& source_window_perms.index(w).thread_id() == entry_lctx.thread_id()
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.l2_locking_thread(whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: source_window_perms.index(w).thread_id(), lock_id: source_window_perms.index(w).token() })
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_leaves_present(w)
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.window_stale_cpus.dom().contains((
                whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.l2_entry_hides_l1(whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
        },
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger entry_lctx.pagetable_window_lock_map().dom().contains((p, w))]
            entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable_ptr && source_window_perms.dom().contains(w)),
        held_pagetable_windows_unchanged(entry_k.pt_mp, entry_k.pt_lower.view(), old(krnl).pt_mp, old(krnl).pt_lower.view(), &entry_lctx),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).view() == entry_k.pt_mp.spec_index(source_pagetable_ptr).view(),
        entry_lctx.thread_id() == old(lctx).thread_id(),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) ==> entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) || (p == child_pagetable_ptr && child_window_perms.dom().contains(w)),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger entry_lctx.pagetable_window_lock_map().dom().contains((p, w))]
            entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) ==> old(lctx).pagetable_window_lock_map().dom().contains((p, w))
                && old(lctx).pagetable_window_lock_map().index((p, w)) == entry_lctx.pagetable_window_lock_map().index((p, w)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).leaves_present(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.no_hidden_user_l4_l3_entries(),
        forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_page_map(p).entry_lock(i).l1_table()]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_tables.dom().contains(p) && pei_valid(i) ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_entry_hides_l1(p, i),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> child_window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger child_window_perms.dom().contains(w)] child_window_perms.dom().contains(w) ==> {
            &&& va_range_2m_windows(*source_range).contains(w)
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (child_pagetable_ptr, w), TypedLockMode::Write)
            &&& child_window_perms.index(w).state() is WriteLock
            &&& child_window_perms.index(w).thread_id() == old(lctx).thread_id()
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: child_window_perms.index(w).thread_id(), lock_id: child_window_perms.index(w).token() })
        },
        endpoint is Some ==> {
            let edp_ptr = endpoint->Some_0;
            let owner = old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn;
            let ctn_ptr = old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().owning_ctn;
            &&& old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr]
            &&& old(krnl).edp_mp.dom().contains(edp_ptr)
            &&& typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write)
            &&& owner == ctn_ptr || old(krnl).ctn_mp.spec_index(owner).view_ghost().subtree_set.view().contains(ctn_ptr)
            &&& endpoint_lock_perm is Some
            &&& endpoint_lock_perm->Some_0.state() is WriteLock && endpoint_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& endpoint_lock_perm->Some_0.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id
        },
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map().dom() =~= set![parent_prc_ptr],
        typed_lock_map_contains_mode(final(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        final(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        final(lctx).endpoint_lock_map().dom().is_empty(),
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map().dom().is_empty(),
        final(lctx).pagetable_window_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, pg_arr: final(krnl).pg_arr, sched_mp: final(krnl).sched_mp, thrd_mp: final(krnl).thrd_mp,
            edp_mp: final(krnl).edp_mp, ..*old(krnl) }),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)]
            old(krnl).prc_mp.dom().contains(p) ==> if p == child_prc_ptr { final(krnl).prc_mp.spec_index(p).locking_thread() is None } else { final(krnl).prc_mp.spec_index(p) == old(krnl).prc_mp.spec_index(p) },
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        kernel_process_nonlock_fields_unchanged(old(krnl).prc_mp, final(krnl).prc_mp),
        forall|p: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(p)]
            old(krnl).thrd_mp.dom().contains(p) ==> if p == new_thrd_ptr { final(krnl).thrd_mp.spec_index(p).locking_thread() is None }
                else { final(krnl).thrd_mp.spec_index(p).locking_thread() == old(krnl).thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(p)]
            old(krnl).edp_mp.dom().contains(p) ==> if endpoint == Some(p) { final(krnl).edp_mp.spec_index(p).locking_thread() is None } else { final(krnl).edp_mp.spec_index(p).locking_thread() == old(krnl).edp_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(p)]
            old(krnl).pt_mp.dom().contains(p) ==> if p == child_pagetable_ptr { final(krnl).pt_mp.spec_index(p).locking_thread() is None }
                else if p == source_pagetable_ptr {
                    final(krnl).pt_mp.spec_index(p).locking_thread() == if old(krnl).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id).dom().is_empty() { RwLockState::None }
                        else { RwLockState::Read { reader_mp: old(krnl).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id) } }
                }
                else { final(krnl).pt_mp.spec_index(p).locking_thread() == old(krnl).pt_mp.spec_index(p).locking_thread() },
        final(krnl).pt_mp.dom() == old(krnl).pt_mp.dom(),
        kernel_pagetable_nonlock_fields_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view()),
        final(krnl).pt_lower.view() =~= old(krnl).pt_lower.view().insert(source_pagetable_ptr, final(krnl).pt_lower.view().spec_index(source_pagetable_ptr)) .insert(child_pagetable_ptr, final(krnl).pt_lower.view().spec_index(child_pagetable_ptr)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks, *source_range),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks, *source_range),
        final(krnl).sched_mp.dom() == old(krnl).sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger scheduler_shards_of(final(krnl).sched_mp.spec_index(s))]
            old(krnl).sched_mp.dom().contains(s) ==> scheduler_shards_of(final(krnl).sched_mp.spec_index(s)) == scheduler_shards_of(old(krnl).sched_mp.spec_index(s)),
        final(krnl).thrd_mp.dom() == old(krnl).thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(t)]
            old(krnl).thrd_mp.dom().contains(t) ==> {
                &&& final(krnl).thrd_mp.spec_index(t).being_killed() == old(krnl).thrd_mp.spec_index(t).being_killed()
                &&& t != current_thrd_ptr && t != new_thrd_ptr ==> final(krnl).thrd_mp.spec_index(t).view() == old(krnl).thrd_mp.spec_index(t).view()
            },
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view() == (Thread { syscall_progress: final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(current_thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
        !final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        final(krnl).thrd_mp.spec_index(new_thrd_ptr).view() == (Thread { edp_descriptors: final(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors, ..old(krnl).thrd_mp.spec_index(new_thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view() == if endpoint is Some {
            old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view().update(0, endpoint)
        } else { old(krnl).thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view() },
        final(krnl).edp_mp.dom() == old(krnl).edp_mp.dom(),
        endpoint is Some ==> final(krnl).edp_mp.dom().contains(endpoint->Some_0),
        forall|e: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(e)]
            old(krnl).edp_mp.dom().contains(e) ==> {
                let a = old(krnl).edp_mp.spec_index(e);
                let b = final(krnl).edp_mp.spec_index(e);
                &&& b.view().queue.view() == a.view().queue.view()
                &&& b.view().queue_state == a.view().queue_state
                &&& b.view().owning_thrds.view() == if endpoint == Some(e) { a.view().owning_thrds.view().insert((new_thrd_ptr, 0usize)) } else { a.view().owning_thrds.view() }
                &&& b.view().owning_ctn == a.view().owning_ctn
                &&& b.being_killed() == a.being_killed()
            },
{
    release_new_container_child_table_locks(krnl, Tracked(&mut *lctx), cpu_id, parent_prc_ptr, child_prc_ptr, new_thrd_ptr, source_pagetable_ptr, child_pagetable_ptr,
        sched_ptr, Tracked(child_process_lock_perm), Tracked(thread_page_lock_perm), Tracked(scheduler_lock_perm), Tracked(source_pagetable_lock_perm),
        Tracked(child_pagetable_lock_perm), source_range, Tracked(source_window_perms), Tracked(child_window_perms), Ghost(entry_k), Ghost(entry_lctx));
    krnl.set_thread_syscall_progress(current_thrd_ptr, Ghost(None), Tracked(&*lctx), Tracked(current_thread_lock_perm));
    match endpoint {
        Some(edp_ptr) => {
            let tracked endpoint_lock_perm = endpoint_lock_perm.tracked_unwrap();
            attach_endpoint_reference_and_unlock(krnl, new_thrd_ptr, edp_ptr, current_thrd_ptr, Tracked(&mut *lctx), Tracked(new_thread_lock_perm), Tracked(endpoint_lock_perm));
        },
        None => krnl.wunlock_thread(new_thrd_ptr, Tracked(&mut *lctx), Tracked(new_thread_lock_perm)),
    }
}

/// Releases the staging thread, the parent process, both containers, and the cpu, leaving no lock held.
/// `lctx` holds no lock but cpu and container locks: what a successful call still holds once its finish step has released
/// everything else.
pub(super) open spec fn new_container_holds_only_cpus_and_containers(lctx: LocalContext) -> bool {
    &&& lctx.page_lock_map().dom().is_empty()
    &&& lctx.pcid_needflush_lock_map().dom().is_empty()
    &&& lctx.cpu_offline_flag_lock_map().dom().is_empty()
    &&& lctx.process_lock_map().dom().is_empty()
    &&& lctx.thread_lock_map().dom().is_empty()
    &&& lctx.endpoint_lock_map().dom().is_empty()
    &&& lctx.scheduler_lock_map().dom().is_empty()
    &&& lctx.pcid_counter_lock_map().dom().is_empty()
    &&& lctx.pcid_allocator_lock_map().dom().is_empty()
    &&& lctx.cpu_set_lock_map().dom().is_empty()
    &&& lctx.pagetable_lock_map().dom().is_empty()
    &&& lctx.pagetable_window_lock_map().dom().is_empty()
    &&& lctx.iommu_table_lock_map().dom().is_empty()
    &&& lctx.iommu_root_table_lock_map().dom().is_empty()
    &&& lctx.holds_no_allocator_locks(PageSize::SZ4k)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ2m)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ1g)
}

fn release_new_container_caller_side_locks(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr,
    parent_prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, Tracked(parent_process_lock_perm): Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr, child_ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        parent_ctn_ptr != child_ctn_ptr,
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        old(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), child_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        old(krnl).prc_mp.dom().contains(parent_prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Zombie,
        parent_process_lock_perm.state() is WriteLock && parent_process_lock_perm.thread_id() == old(lctx).thread_id(),
        parent_process_lock_perm.token() == old(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state is RUNNING,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        current_thread_lock_perm.state() is WriteLock && current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        new_container_holds_only_cpus_and_containers(*final(lctx)),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) }),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)]
            old(krnl).prc_mp.dom().contains(p) ==> if p == parent_prc_ptr { final(krnl).prc_mp.spec_index(p).locking_thread() is None }
                else { final(krnl).prc_mp.spec_index(p).locking_thread() == old(krnl).prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(p)]
            old(krnl).thrd_mp.dom().contains(p) ==> if p == current_thrd_ptr { final(krnl).thrd_mp.spec_index(p).locking_thread() is None }
                else { final(krnl).thrd_mp.spec_index(p).locking_thread() == old(krnl).thrd_mp.spec_index(p).locking_thread() },
        kernel_cpu_nonlock_fields_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr),
        kernel_process_nonlock_fields_unchanged(old(krnl).prc_mp, final(krnl).prc_mp),
        final(krnl).thrd_mp.dom() == old(krnl).thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(t)]
            old(krnl).thrd_mp.dom().contains(t) ==> final(krnl).thrd_mp.spec_index(t).being_killed() == old(krnl).thrd_mp.spec_index(t).being_killed() && final(krnl).thrd_mp.spec_index(t).view() == old(krnl).thrd_mp.spec_index(t).view(),
{
    krnl.wunlock_thread(current_thrd_ptr, Tracked(&mut *lctx), Tracked(current_thread_lock_perm));
    krnl.wunlock_process(parent_prc_ptr, Tracked(&mut *lctx), Tracked(parent_process_lock_perm));
    proof {
        assert(kernel_cpu_nonlock_fields_unchanged(old(krnl).cpu_arr, krnl.cpu_arr) && kernel_process_nonlock_fields_unchanged(old(krnl).prc_mp, krnl.prc_mp)) by {
            broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged);
        };
    }
}
}

// ---- syscall_new_container_child_table_release.rs ----
verus! {
/// First release phase of the child's root-thread creation: unlocks the child's and the parent's held windows of the range, the
/// child process, both page tables, the new thread's page, and the scheduler shard, leaving the thread and endpoint locks held.
pub(super) fn release_new_container_child_table_locks(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, parent_prc_ptr: RwLockProcessPtr, child_prc_ptr: RwLockProcessPtr,
    new_thrd_ptr: RwLockThreadPtr, source_pagetable_ptr: RwLockPageTableRoot, child_pagetable_ptr: RwLockPageTableRoot, sched_ptr: RwLockSchedulerPtr,
    Tracked(child_process_lock_perm): Tracked<LockPerm>, Tracked(thread_page_lock_perm): Tracked<LockPerm>, Tracked(scheduler_lock_perm): Tracked<LockPerm>,
    Tracked(source_pagetable_lock_perm): Tracked<LockPerm>, Tracked(child_pagetable_lock_perm): Tracked<LockPerm>, source_range: &VaRange4k,
    Tracked(source_window_perms): Tracked<Map<WindowVa, LockPerm>>, Tracked(child_window_perms): Tracked<Map<WindowVa, LockPerm>>,
    Ghost(entry_k): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(new_thrd_ptr)],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr, child_prc_ptr],
        old(lctx).scheduler_lock_map().dom() =~= set![(sched_ptr, cpu_id)],
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, child_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        parent_prc_ptr != child_prc_ptr,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).being_killed(),
        old(krnl).prc_mp.dom().contains(child_prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(child_prc_ptr).being_killed(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) && old(krnl).ctn_mp.spec_index(c).killer_info() is Some
            ==> old(krnl).ctn_mp.spec_index(c).killer_info()->Some_0.prc_ptr != child_prc_ptr,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().state.view() is Running,
        child_process_lock_perm.state() is WriteLock && child_process_lock_perm.thread_id() == old(lctx).thread_id(),
        child_process_lock_perm.token() == old(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread()->Write_lock_id,
        page_ptr_valid(new_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(new_thrd_ptr), TypedLockMode::Write),
        thread_page_lock_perm.state() is WriteLock && thread_page_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(new_thrd_ptr)).view().locking_thread()->Write_lock_id,
        old(krnl).sched_mp.dom().contains(sched_ptr),
        typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        scheduler_lock_perm.state() is WriteLock && scheduler_lock_perm.thread_id() == old(lctx).thread_id(),
        scheduler_lock_perm.token() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        source_pagetable_ptr != child_pagetable_ptr,
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock && source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.token()),
        old(krnl).pt_mp.dom().contains(child_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        child_pagetable_lock_perm.state() is WriteLock && child_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        child_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(child_pagetable_ptr).locking_thread()->Write_lock_id,
        source_range.wf(),
        source_range.len > 0,
        entry_k.pt_mp.dom().contains(source_pagetable_ptr),
        whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).wf(),
        entry_k.pt_mp.spec_index(source_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().dom().contains(source_range.view().spec_index(j))
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index(source_range.view().spec_index(j)).is_io
        },
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger source_window_perms.dom().contains(w)] source_window_perms.dom().contains(w) ==> {
            &&& va_range_2m_windows(*source_range).contains(w)
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(entry_lctx.pagetable_window_lock_map(), (source_pagetable_ptr, w), TypedLockMode::Write)
            &&& source_window_perms.index(w).state() is WriteLock
            &&& source_window_perms.index(w).thread_id() == entry_lctx.thread_id()
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.l2_locking_thread(whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: source_window_perms.index(w).thread_id(), lock_id: source_window_perms.index(w).token() })
            &&& whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_leaves_present(w)
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.window_stale_cpus.dom().contains((
                whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
            &&& !whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).lower.l2_entry_hides_l1(whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
        },
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger entry_lctx.pagetable_window_lock_map().dom().contains((p, w))]
            entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable_ptr && source_window_perms.dom().contains(w)),
        held_pagetable_windows_unchanged(entry_k.pt_mp, entry_k.pt_lower.view(), old(krnl).pt_mp, old(krnl).pt_lower.view(), &entry_lctx),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).view() == entry_k.pt_mp.spec_index(source_pagetable_ptr).view(),
        entry_lctx.thread_id() == old(lctx).thread_id(),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) ==> entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) || (p == child_pagetable_ptr && child_window_perms.dom().contains(w)),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger entry_lctx.pagetable_window_lock_map().dom().contains((p, w))]
            entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) ==> old(lctx).pagetable_window_lock_map().dom().contains((p, w))
                && old(lctx).pagetable_window_lock_map().index((p, w)) == entry_lctx.pagetable_window_lock_map().index((p, w)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).leaves_present(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.no_hidden_user_l4_l3_entries(),
        forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_page_map(p).entry_lock(i).l1_table()]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_tables.dom().contains(p) && pei_valid(i) ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_entry_hides_l1(p, i),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> child_window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger child_window_perms.dom().contains(w)] child_window_perms.dom().contains(w) ==> {
            &&& va_range_2m_windows(*source_range).contains(w)
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (child_pagetable_ptr, w), TypedLockMode::Write)
            &&& child_window_perms.index(w).state() is WriteLock
            &&& child_window_perms.index(w).thread_id() == old(lctx).thread_id()
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: child_window_perms.index(w).thread_id(), lock_id: child_window_perms.index(w).token() })
        },
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map().dom() =~= set![parent_prc_ptr],
        typed_lock_map_contains_mode(final(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map().dom().is_empty(),
        final(lctx).pagetable_window_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, pg_arr: final(krnl).pg_arr, sched_mp: final(krnl).sched_mp, ..*old(krnl) }),
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)]
            old(krnl).prc_mp.dom().contains(p) ==> if p == child_prc_ptr { final(krnl).prc_mp.spec_index(p).locking_thread() is None } else { final(krnl).prc_mp.spec_index(p) == old(krnl).prc_mp.spec_index(p) },
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        kernel_process_nonlock_fields_unchanged(old(krnl).prc_mp, final(krnl).prc_mp),
        forall|p: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(p)]
            old(krnl).pt_mp.dom().contains(p) ==> if p == child_pagetable_ptr { final(krnl).pt_mp.spec_index(p).locking_thread() is None }
                else if p == source_pagetable_ptr {
                    final(krnl).pt_mp.spec_index(p).locking_thread() == if old(krnl).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id).dom().is_empty() { RwLockState::None }
                        else { RwLockState::Read { reader_mp: old(krnl).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id) } }
                }
                else { final(krnl).pt_mp.spec_index(p).locking_thread() == old(krnl).pt_mp.spec_index(p).locking_thread() },
        final(krnl).pt_mp.dom() == old(krnl).pt_mp.dom(),
        kernel_pagetable_nonlock_fields_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view()),
        final(krnl).pt_lower.view() =~= old(krnl).pt_lower.view().insert(source_pagetable_ptr, final(krnl).pt_lower.view().spec_index(source_pagetable_ptr)) .insert(child_pagetable_ptr, final(krnl).pt_lower.view().spec_index(child_pagetable_ptr)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks, *source_range),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks, *source_range),
        final(krnl).sched_mp.dom() == old(krnl).sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger scheduler_shards_of(final(krnl).sched_mp.spec_index(s))]
            old(krnl).sched_mp.dom().contains(s) ==> scheduler_shards_of(final(krnl).sched_mp.spec_index(s)) == scheduler_shards_of(old(krnl).sched_mp.spec_index(s)),
{
    hide(typed_lock_maps_aligned);
    krnl.unlock_pagetable_range_existing_windows::<true>(child_pagetable_ptr, source_range, Tracked(&child_pagetable_lock_perm), Tracked(&mut *lctx), Tracked(child_window_perms));
    krnl.unlock_pagetable_range_existing_windows::<false>(source_pagetable_ptr, source_range, Tracked(&source_pagetable_lock_perm), Tracked(&mut *lctx), Tracked(source_window_perms));
    krnl.wunlock_process(child_prc_ptr, Tracked(&mut *lctx), Tracked(child_process_lock_perm));
    krnl.runlock_pagetable(cpu_id, source_pagetable_ptr, Tracked(&mut *lctx), Tracked(source_pagetable_lock_perm));
    krnl.wunlock_pagetable(child_pagetable_ptr, Tracked(&mut *lctx), Tracked(child_pagetable_lock_perm));
    krnl.wunlock_page(page_ptr2page_index(new_thrd_ptr), Tracked(&mut *lctx), Tracked(thread_page_lock_perm));
    krnl.wunlock_scheduler_shard(sched_ptr, cpu_id, Tracked(&mut *lctx), Tracked(scheduler_lock_perm));
    proof {
        assert(kernel_process_nonlock_fields_unchanged(old(krnl).prc_mp, krnl.prc_mp)
            && kernel_pagetable_nonlock_fields_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), krnl.pt_mp, krnl.pt_lower.view())) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); broadcast use kernel_pagetable_nonlock_fields_unchanged_transitive;
        };
    }
}
}

// ---- syscall_new_container_cpu.rs ----
verus! {
/// Moves the write-held Off CPU from the parent CPU set into the child CPU set,
/// then releases that CPU and both CPU sets.
pub(super) fn transfer_new_container_cpu(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr,
    parent_cpu_set: RwLockCpuSetPtr, child_cpu_set: RwLockCpuSetPtr, transfer_cpu_id: CpuId, Tracked(transfer_cpu_lock_perm): Tracked<LockPerm>,
    Tracked(parent_cpu_set_lock_perm): Tracked<LockPerm>, Tracked(child_cpu_set_lock_perm): Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(krnl).cpu_hw_cr3_pcid[transfer_cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_pcid),
        parent_ctn_ptr != child_ctn_ptr,
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        old(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().cpu_set == parent_cpu_set,
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().cpu_set == child_cpu_set,
        old(krnl).cpu_set_mp.spec_index(parent_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id),
        old(lctx).cpu_set_lock_map().dom() =~= set![parent_cpu_set, child_cpu_set],
        typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), parent_cpu_set, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), child_cpu_set, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), transfer_cpu_id, TypedLockMode::Write),
        transfer_cpu_id != old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[transfer_cpu_id as int] is Off,
        transfer_cpu_lock_perm.state() is WriteLock,
        transfer_cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        transfer_cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().locking_thread()->Write_lock_id,
        parent_cpu_set_lock_perm.state() is WriteLock,
        parent_cpu_set_lock_perm.thread_id() == old(lctx).thread_id(),
        parent_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(parent_cpu_set).locking_thread()->Write_lock_id,
        child_cpu_set_lock_perm.state() is WriteLock,
        child_cpu_set_lock_perm.thread_id() == old(lctx).thread_id(),
        child_cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(child_cpu_set).locking_thread()->Write_lock_id,
        !old(krnl).cpu_set_mp.spec_index(parent_cpu_set).being_killed() && !old(krnl).cpu_set_mp.spec_index(child_cpu_set).being_killed(),
    ensures
        final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view() == (CpuView {
            owning_ctn: child_ctn_ptr, ctn_depth: old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().depth,
            ..old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view()
        }),
        final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().locking_thread() is None,
        final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().being_killed(),
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map().remove(transfer_cpu_id),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_set_mp: final(krnl).cpu_set_mp, ..*old(krnl) }),
        final(krnl).cpu_set_mp.spec_index(parent_cpu_set).locking_thread() is None,
        final(krnl).cpu_set_mp.spec_index(child_cpu_set).locking_thread() is None,
        !final(krnl).cpu_set_mp.spec_index(parent_cpu_set).being_killed() && !final(krnl).cpu_set_mp.spec_index(child_cpu_set).being_killed(),
        forall|p: RwLockCpuSetPtr| #![trigger final(krnl).cpu_set_mp.spec_index(p)]
            old(krnl).cpu_set_mp.dom().contains(p) && p != parent_cpu_set && p != child_cpu_set ==> final(krnl).cpu_set_mp.spec_index(p) == old(krnl).cpu_set_mp.spec_index(p),
        forall|cpu_id: CpuId| #![trigger final(krnl).cpu_arr.spec_index(cpu_id)]
            index_valid(NUM_CPUS, cpu_id) && cpu_id != transfer_cpu_id ==> final(krnl).cpu_arr.spec_index(cpu_id) == old(krnl).cpu_arr.spec_index(cpu_id),
{
    proof {
        assert({
            &&& krnl.ctn_mp.view().spec_index(child_ctn_ptr).is_init()
            &&& krnl.ctn_mp.view().spec_index(child_ctn_ptr).addr() == child_ctn_ptr
        }) by { container_objects_wf_at(krnl.ctn_mp, child_ctn_ptr); };
        assert({
            &&& krnl.cpu_set_mp.dom().contains(parent_cpu_set)
            &&& krnl.cpu_set_mp.dom().contains(child_cpu_set)
            &&& parent_cpu_set != child_cpu_set
        }) by { container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, parent_ctn_ptr); container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, child_ctn_ptr); };
        assert({
            &&& krnl.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off
            &&& krnl.cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == parent_ctn_ptr
            &&& !krnl.cpu_set_mp.spec_index(child_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& krnl.cpu_set_mp.spec_index(parent_cpu_set).view().owned_cpus.view().contains(transfer_cpu_id)
            &&& krnl.cpu_set_mp.spec_index(parent_cpu_set).inv()
            &&& krnl.cpu_set_mp.spec_index(child_cpu_set).inv()
            &&& krnl.cpu_set_mp.perms_wf()
            &&& krnl.cpu_arr.inv()
            &&& krnl.cpu_arr.spec_index(transfer_cpu_id).view().is_init()
            &&& krnl.cpu_arr.spec_index(transfer_cpu_id).view().view().wf()
            &&& !krnl.cpu_arr.spec_index(transfer_cpu_id).view().being_killed()
        }) by {
            cpu_set_objects_wf_implies_map_perms_wf(krnl.cpu_set_mp); cpu_set_objects_wf_at(krnl.cpu_set_mp, parent_cpu_set); cpu_set_objects_wf_at(krnl.cpu_set_mp, child_cpu_set);
            container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, parent_ctn_ptr, transfer_cpu_id); container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, child_ctn_ptr, transfer_cpu_id);
            cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), transfer_cpu_id); thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, transfer_cpu_id);
        };
    }
    let child_container_depth = krnl.ctn_mp.borrow_rodata(child_ctn_ptr).borrow().depth;
    let ghost locked_k = *krnl;
    {
        let parent_set = krnl.cpu_set_mp.borrow_mut_typed(parent_cpu_set, Ghost(lctx.cpu_set_lock_map()), Tracked(&*lctx), Tracked(&parent_cpu_set_lock_perm));
        parent_set.owned_cpus.remove(transfer_cpu_id);
        let child_set = krnl.cpu_set_mp.borrow_mut_typed(child_cpu_set, Ghost(lctx.cpu_set_lock_map()), Tracked(&*lctx), Tracked(&child_cpu_set_lock_perm));
        child_set.owned_cpus.insert_off(transfer_cpu_id);
        let transfer_cpu = krnl.cpu_arr.borrow_mut_typed(transfer_cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&transfer_cpu_lock_perm));
        transfer_cpu.transfer_off_cpu_to_container(child_ctn_ptr, child_container_depth);
    }
    proof {
        assert(new_container_cpu_transfer_eof_transition_framing(locked_k, *krnl, parent_ctn_ptr, child_ctn_ptr, parent_cpu_set, child_cpu_set, transfer_cpu_id, lctx.thread_id())) by {
            reveal(new_container_cpu_transfer_eof_transition_framing);
        };
        new_container_cpu_transfer_eof(locked_k, *krnl, parent_ctn_ptr, child_ctn_ptr, parent_cpu_set, child_cpu_set, transfer_cpu_id, lctx.thread_id());
        assert(!krnl.cpu_set_mp.spec_index(parent_cpu_set).being_killed() && !krnl.cpu_set_mp.spec_index(child_cpu_set).being_killed()) by { reveal(new_container_cpu_transfer_eof_transition_framing); };
        assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(LockedArray::typed_lock_map_aligned); };
    }
    krnl.wunlock_cpu(transfer_cpu_id, Tracked(&mut *lctx), Tracked(transfer_cpu_lock_perm));
    krnl.wunlock_cpu_set(child_cpu_set, Tracked(&mut *lctx), Tracked(child_cpu_set_lock_perm));
    krnl.wunlock_cpu_set(parent_cpu_set, Tracked(&mut *lctx), Tracked(parent_cpu_set_lock_perm));
}
}
