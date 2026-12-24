use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_new_container_spec::{new_container_exit_step, new_container_exit_step_pre, new_container_child_release_step, new_container_child_release_step_pre};
#[cfg(verus_keep_ghost)]
use super::syscall_new_container_trace::{new_container_exit_step_from_u, new_container_exit_step_pre_from_k, new_container_child_release_step_from_k};
#[cfg(verus_keep_ghost)]
use super::syscall_new_container_share_eof::{create_new_container_root_thread_and_unlock_eof, create_new_container_root_thread_and_unlock_eof_transition_framing};
use super::syscall_new_container_cpu::transfer_new_container_cpu;
use super::syscall_new_container_share_helpers::release_new_container_root_thread_locks_and_attach_endpoint;
#[cfg(verus_keep_ghost)]
use super::syscall_new_container_share_helpers::new_container_holds_only_cpus_and_containers;
#[cfg(not(feature = "split-crates"))]
use crate::implementation::create_thread_from_staged_page::create_thread_from_staged_page_merged;

verus! {
/// Moves the Off CPU and the staged root-thread page into the child container,
/// and closes the container-creation step; returns the state that step ends in.
pub(super) fn end_new_container_created_step(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, caller_cpu_id: CpuId,
    transfer_cpu_id: CpuId, parent_cpu_set: RwLockCpuSetPtr, child_cpu_set: RwLockCpuSetPtr, parent_ctn_ptr: RwLockContainerPtr,
    parent_prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, source_pagetable_ptr: RwLockPageTableRoot,
    child_ctn_ptr: RwLockContainerPtr, child_prc_ptr: RwLockProcessPtr, child_pagetable_ptr: RwLockPageTableRoot,
    thread_pg_ptr: PagePtr, Tracked(parent_container_lock_perm): Tracked<&LockPerm>,
    Tracked(child_container_lock_perm): Tracked<&LockPerm>, Tracked(thread_page_lock_perm): Tracked<&LockPerm>,
    transfer_cpu_lock_perm: Tracked<LockPerm>, parent_cpu_set_lock_perm: Tracked<LockPerm>, child_cpu_set_lock_perm: Tracked<LockPerm>,
) -> (ret: Ghost<KernelK>)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        caller_cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[caller_cpu_id as int] is InStep,
        index_valid(NUM_CPUS, transfer_cpu_id),
        transfer_cpu_id != caller_cpu_id,
        old(krnl).cpu_hw_cr3_pcid[transfer_cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().current_pcid),
        page_ptr_valid(thread_pg_ptr),
        parent_ctn_ptr != child_ctn_ptr,
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(thread_pg_ptr)],
        old(lctx).cpu_lock_map().dom() =~= set![caller_cpu_id, transfer_cpu_id],
        old(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr, child_ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr, child_prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom() =~= set![parent_cpu_set, child_cpu_set],
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, child_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(thread_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), child_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), caller_cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), transfer_cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), parent_cpu_set, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), child_cpu_set, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        !old(steps).snapshot_k().prc_mp.dom().contains(child_prc_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == set![thread_pg_ptr],
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        old(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed(),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().parent == Some(parent_ctn_ptr),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().cpu_set == parent_cpu_set,
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().cpu_set == child_cpu_set,
        old(krnl).cpu_set_mp.spec_index(parent_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id),
        transfer_cpu_lock_perm.view().state() is WriteLock,
        transfer_cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
        transfer_cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(transfer_cpu_id).view().locking_thread()->Write_lock_id,
        parent_cpu_set_lock_perm.view().state() is WriteLock,
        parent_cpu_set_lock_perm.view().thread_id() == old(lctx).thread_id(),
        parent_cpu_set_lock_perm.view().token() == old(krnl).cpu_set_mp.spec_index(parent_cpu_set).locking_thread()->Write_lock_id,
        child_cpu_set_lock_perm.view().state() is WriteLock,
        child_cpu_set_lock_perm.view().thread_id() == old(lctx).thread_id(),
        child_cpu_set_lock_perm.view().token() == old(krnl).cpu_set_mp.spec_index(child_cpu_set).locking_thread()->Write_lock_id,
        !old(krnl).cpu_set_mp.spec_index(parent_cpu_set).being_killed() && !old(krnl).cpu_set_mp.spec_index(child_cpu_set).being_killed(),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().owned_pgs.view().contains(thread_pg_ptr),
        parent_container_lock_perm.state() is WriteLock,
        parent_container_lock_perm.thread_id() == old(lctx).thread_id(),
        parent_container_lock_perm.token() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread()->Write_lock_id,
        child_container_lock_perm.state() is WriteLock,
        child_container_lock_perm.thread_id() == old(lctx).thread_id(),
        child_container_lock_perm.token() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(child_prc_ptr),
        !old(krnl).prc_mp.spec_index(child_prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata().view().pt_ptr == child_pagetable_ptr,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().it_ptr is None,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().owning_ctn == parent_ctn_ptr,
        thread_page_lock_perm.state() is WriteLock,
        thread_page_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().locking_thread()->Write_lock_id,
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view() == old(steps).view().push(final(steps).view().last()),
        final(steps).view().last().old_u == kernel_k_to_kernel_u(old(steps).snapshot_k()),
        final(steps).view().last().new_u == kernel_k_to_kernel_u(ret.view()),
        ret.view().inv(),
        ret.view() == (KernelK { pg_arr: ret.view().pg_arr, ctn_mp: ret.view().ctn_mp, cpu_arr: ret.view().cpu_arr, cpu_set_mp: ret.view().cpu_set_mp, sched_mp: ret.view().sched_mp, ..*old(krnl) }),
        ret.view().cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, transfer_cpu_id),
        ret.view().cpu_arr.spec_index(transfer_cpu_id).value.view().view().owning_ctn == child_ctn_ptr,
        ret.view().cpu_arr.spec_index(transfer_cpu_id).value.view().view().state == old(krnl).cpu_arr.spec_index(transfer_cpu_id).value.view().view().state,
        ret.view().cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_prc == old(krnl).cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_prc,
        ret.view().cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_thrd == old(krnl).cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_thrd,
        ret.view().cpu_arr.spec_index(transfer_cpu_id).value.locking_thread() is None,
        ret.view().cpu_arr.spec_index(transfer_cpu_id).value.being_killed() == old(krnl).cpu_arr.spec_index(transfer_cpu_id).value.being_killed(),
        forall|s: RwLockSchedulerPtr| #![trigger ret.view().sched_mp.spec_index(s)] old(krnl).sched_mp.dom().contains(s) ==>
            scheduler_shards_of(ret.view().sched_mp.spec_index(s)) == scheduler_shards_of(old(krnl).sched_mp.spec_index(s)),
        ret.view().cpu_set_mp.spec_index(old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().cpu_set).locking_thread() is None,
        ret.view().cpu_set_mp.spec_index(old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().cpu_set).locking_thread() is None,
        forall|p: RwLockCpuSetPtr| #![trigger ret.view().cpu_set_mp.spec_index(p)] old(krnl).cpu_set_mp.dom().contains(p) && p != old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().cpu_set
            && p != old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().cpu_set ==> ret.view().cpu_set_mp.spec_index(p).locking_thread() == old(krnl).cpu_set_mp.spec_index(p).locking_thread(),
        forall|p: RwLockCpuSetPtr| #![trigger ret.view().cpu_set_mp.spec_index(p)] old(krnl).cpu_set_mp.dom().contains(p) ==> ret.view().cpu_set_mp.spec_index(p).being_killed() == old(krnl).cpu_set_mp.spec_index(p).being_killed(),
        ret.view().ctn_mp.dom() == old(krnl).ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger ret.view().ctn_mp.spec_index(c)] old(krnl).ctn_mp.dom().contains(c) ==> {
            &&& ret.view().ctn_mp.spec_index(c).view_rodata() == old(krnl).ctn_mp.spec_index(c).view_rodata()
            &&& ret.view().ctn_mp.spec_index(c).view_ghost() == old(krnl).ctn_mp.spec_index(c).view_ghost()
            &&& ret.view().ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread()
            &&& ret.view().ctn_mp.spec_index(c).write_owner_u() == old(krnl).ctn_mp.spec_index(c).write_owner_u()
            &&& ret.view().ctn_mp.spec_index(c).being_killed() == old(krnl).ctn_mp.spec_index(c).being_killed()
            &&& ret.view().ctn_mp.spec_index(c).view() == (Container { owned_pgs: ret.view().ctn_mp.spec_index(c).view().owned_pgs, ..old(krnl).ctn_mp.spec_index(c).view() })
            &&& ret.view().ctn_mp.spec_index(c).view().owned_pgs.view() == if c == parent_ctn_ptr { old(krnl).ctn_mp.spec_index(c).view().owned_pgs.view().remove(thread_pg_ptr) }
                else if c == child_ctn_ptr { old(krnl).ctn_mp.spec_index(c).view().owned_pgs.view().insert(thread_pg_ptr) } else { old(krnl).ctn_mp.spec_index(c).view().owned_pgs.view() }
        },
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(thread_pg_ptr)],
        final(lctx).cpu_lock_map().dom() =~= set![caller_cpu_id],
        final(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr, child_ctn_ptr],
        final(lctx).process_lock_map().dom() =~= set![parent_prc_ptr, child_prc_ptr],
        final(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        held_endpoints_unchanged(old(krnl).edp_mp, final(krnl).edp_mp, old(lctx)),
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, child_pagetable_ptr],
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).iommu_root_table_lock_map().dom().is_empty(),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        final(lctx).pcid_needflush_lock_map().dom().is_empty(),
        final(lctx).pcid_counter_lock_map().dom().is_empty(),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(thread_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), caller_cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).container_lock_map(), child_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_lock() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_lock(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().is_init() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().is_init(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().view() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_rodata() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_rodata(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().control() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[caller_cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[caller_cpu_id as int].view(),
        final(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq,
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().retire_ready.view() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().retire_ready.view(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).write_owner_u() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).write_owner_u(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view() == (Container { owned_pgs: final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().owned_pgs, ..old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view() }),
        final(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).view().uppertree_seq == old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().uppertree_seq,
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).view().retire_ready.view() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().retire_ready.view(),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed(),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).view() == (Container { owned_pgs: final(krnl).ctn_mp.spec_index(child_ctn_ptr).view().owned_pgs, ..old(krnl).ctn_mp.spec_index(child_ctn_ptr).view() }),
        final(krnl).prc_mp.dom().contains(parent_prc_ptr),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).is_init() == old(krnl).prc_mp.spec_index(parent_prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view() == old(krnl).prc_mp.spec_index(parent_prc_ptr).view(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).control() == old(krnl).prc_mp.spec_index(parent_prc_ptr).control(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view().uppertree_seq == old(krnl).prc_mp.spec_index(parent_prc_ptr).view().uppertree_seq,
        final(krnl).prc_mp.dom().contains(child_prc_ptr),
        final(krnl).prc_mp.spec_index(child_prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(child_prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).is_init() == old(krnl).prc_mp.spec_index(child_prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).view() == old(krnl).prc_mp.spec_index(child_prc_ptr).view(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).control() == old(krnl).prc_mp.spec_index(child_prc_ptr).control(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).view().uppertree_seq == old(krnl).prc_mp.spec_index(child_prc_ptr).view().uppertree_seq,
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view_lock() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view_lock(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).is_init() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).is_init(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view_rodata() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view_rodata(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).control() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).control(),
        final(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        final(krnl).pt_mp.dom().contains(child_pagetable_ptr),
        final(krnl).pt_mp.spec_index(child_pagetable_ptr) == old(krnl).pt_mp.spec_index(child_pagetable_ptr),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        final(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().owning_ctn == child_ctn_ptr,
        thread_page_lock_perm.token() == final(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().locking_thread()->Write_lock_id,
{
    proof {
        assert(krnl.cpu_op.view().view()[transfer_cpu_id as int] is Off) by {
            cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, transfer_cpu_id); container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, parent_ctn_ptr);
            cpu_set_objects_wf_at(krnl.cpu_set_mp, parent_cpu_set); container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, parent_ctn_ptr, transfer_cpu_id);
        };
    }
    transfer_new_container_cpu(krnl, Tracked(&mut *lctx), parent_ctn_ptr, child_ctn_ptr, parent_cpu_set, child_cpu_set, transfer_cpu_id, transfer_cpu_lock_perm, parent_cpu_set_lock_perm, child_cpu_set_lock_perm);
    transfer_staged_4k_page_to_child_container(krnl, Tracked(&mut *lctx), thread_pg_ptr, current_thrd_ptr, parent_ctn_ptr, child_ctn_ptr, Tracked(thread_page_lock_perm), Tracked(parent_container_lock_perm), Tracked(child_container_lock_perm));
    proof {
        assert(kernel_process_added(&steps.snapshot_k(), &*krnl, child_prc_ptr)) by { reveal(kernel_process_added); };
        assert(krnl.prc_mp.spec_index(child_prc_ptr).view().pt_ptr == child_pagetable_ptr) by { process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, child_prc_ptr); };
    }
    let ghost created = *krnl;
    let ghost created_lctx = *lctx;
    proof {
        krnl.kernel_step_boundary_process_added(&mut *lctx, &mut *steps, child_prc_ptr, current_thrd_ptr);
        assert(created_lctx.container_lock_map().dom().contains(parent_ctn_ptr));
    }
    Ghost(created)
}

/// Shares the parent's page range into the child process's page table; directory
/// pages are funded by the parent thread and moved into the child container. Returns
/// the perms of the child's windows of the range, which stay held.
pub(super) fn share_new_container_range(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, caller_cpu_id: CpuId,
    source_range: &VaRange4k, parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr, parent_prc_ptr: RwLockProcessPtr,
    child_prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, source_pagetable_ptr: RwLockPageTableRoot,
    child_pagetable_ptr: RwLockPageTableRoot, child_allocator_4k_ptr: RwLockPageAllocatorPtr, thread_pg_ptr: PagePtr,
    Tracked(parent_container_lock_perm): Tracked<&LockPerm>, Tracked(child_container_lock_perm): Tracked<&LockPerm>,
    Tracked(current_thread_lock_perm): Tracked<&LockPerm>, Tracked(source_pagetable_lock_perm): Tracked<&LockPerm>,
    Tracked(child_pagetable_lock_perm): Tracked<&LockPerm>, Ghost(record): Ghost<NewContainerProgress>, Ghost(entry_k): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
) -> (ret: Tracked<Map<WindowVa, LockPerm>>)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        index_valid(NUM_CPUS, caller_cpu_id),
        caller_cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[caller_cpu_id as int] is InStep,
        parent_ctn_ptr != child_ctn_ptr,
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(thread_pg_ptr)],
        old(lctx).cpu_lock_map().dom() =~= set![caller_cpu_id],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr, child_prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, child_pagetable_ptr],
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), caller_cpu_id, TypedLockMode::Write),
        !(old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().state is Off),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        old(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), child_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed(),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().parent == Some(parent_ctn_ptr),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().allc_ptr_4k == child_allocator_4k_ptr,
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().uppertree_seq.view() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq.view().push(parent_ctn_ptr),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth)),
        parent_container_lock_perm.state() is WriteLock,
        parent_container_lock_perm.thread_id() == old(lctx).thread_id(),
        parent_container_lock_perm.token() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread()->Write_lock_id,
        child_container_lock_perm.state() is WriteLock,
        child_container_lock_perm.thread_id() == old(lctx).thread_id(),
        child_container_lock_perm.token() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(parent_prc_ptr),
        old(krnl).prc_mp.dom().contains(child_prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(child_prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().state.view() is Creating,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata().view().owning_ctn == child_ctn_ptr,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata().view().pt_ptr == child_pagetable_ptr,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr == source_pagetable_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: caller_cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == set![thread_pg_ptr],
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view().is_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_1g.view().is_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k {
            source_range: *source_range, target_range: *source_range, shared: 0,
            directory: Map4kDirectory::None, origin: Share4kOrigin::NewContainer(NewContainerProgress { child_ctn: Some(child_ctn_ptr), ..record }),
        }),
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().root_prc == child_prc_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 1 + 3 * source_range.len,
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        old(krnl).pt_mp.dom().contains(child_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.token()),
        child_pagetable_lock_perm.state() is WriteLock,
        child_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        child_pagetable_lock_perm.token() == old(krnl).pt_mp.spec_index(child_pagetable_ptr).locking_thread()->Write_lock_id,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).is_empty(),
        old(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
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
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(entry_k.pt_mp, entry_k.pt_lower.view(), source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                ==> entry_lctx.pagetable_window_lock_map().dom().contains((source_pagetable_ptr, w)),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger entry_lctx.pagetable_window_lock_map().dom().contains((p, w))]
            entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) ==> p == source_pagetable_ptr,
        held_pagetable_windows_unchanged(entry_k.pt_mp, entry_k.pt_lower.view(), old(krnl).pt_mp, old(krnl).pt_lower.view(), &entry_lctx),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).view() == entry_k.pt_mp.spec_index(source_pagetable_ptr).view(),
        old(lctx).pagetable_window_lock_map() == entry_lctx.pagetable_window_lock_map(),
        entry_lctx.thread_id() == old(lctx).thread_id(),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(krnl).prc_mp.spec_index(child_prc_ptr).view().pt_ptr == child_pagetable_ptr,
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view().pt_ptr == source_pagetable_ptr,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() + source_range.len <= final(steps).view().len(),
        forall|j: int| #![trigger final(steps).view()[j]] 0 <= j < old(steps).view().len() ==> final(steps).view()[j] == old(steps).view()[j],
        forall|j: int| #![trigger final(steps).view()[j]] old(steps).view().len() <= j < final(steps).view().len() ==>
            share_4k_middle_step(final(steps).view()[j], caller_cpu_id),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        nonwindow_typed_lock_maps_unchanged(old(lctx), final(lctx)),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) ==> entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) || (p == child_pagetable_ptr && ret.view().dom().contains(w)),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger entry_lctx.pagetable_window_lock_map().dom().contains((p, w))]
            entry_lctx.pagetable_window_lock_map().dom().contains((p, w)) ==> final(lctx).pagetable_window_lock_map().dom().contains((p, w))
                && final(lctx).pagetable_window_lock_map().index((p, w)) == entry_lctx.pagetable_window_lock_map().index((p, w)),
        held_endpoints_unchanged(old(krnl).edp_mp, final(krnl).edp_mp, old(lctx)),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        final(krnl).irt.view().owners() == final(steps).snapshot_k().irt.view().owners(),
        final(krnl).irt.view().iommu_roots() == final(steps).snapshot_k().irt.view().iommu_roots(),
        final(krnl).cpu_tlb.view() == final(steps).snapshot_k().cpu_tlb.view(),
        final(krnl).iommu_tlb.view() == final(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_lock() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_lock(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().is_init() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().is_init(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().view() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_rodata() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view_rodata(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(caller_cpu_id).view().control() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[caller_cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[caller_cpu_id as int].view(),
        held_pagetable_windows_unchanged(entry_k.pt_mp, entry_k.pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), &entry_lctx),
        final(krnl).pt_mp.spec_index(source_pagetable_ptr).view() == entry_k.pt_mp.spec_index(source_pagetable_ptr).view(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).leaves_present(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        final(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        final(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.no_hidden_user_l4_l3_entries(),
        forall|p: PageMapPtr, i: L2Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_page_map(p).entry_lock(i).l1_table()]
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_tables.dom().contains(p) && pei_valid(i) ==> !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_entry_hides_l1(p, i),
        final(krnl).pt_mp.spec_index(child_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(source_range.start),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> ret.view().dom().contains(w),
        forall|w: WindowVa| #![trigger ret.view().dom().contains(w)] ret.view().dom().contains(w) ==> {
            &&& va_range_2m_windows(*source_range).contains(w)
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (child_pagetable_ptr, w), TypedLockMode::Write)
            &&& ret.view().index(w).state() is WriteLock
            &&& ret.view().index(w).thread_id() == final(lctx).thread_id()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).lower.l2_locking_thread(
                whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                == (RwLockState::Write { thrd_id: ret.view().index(w).thread_id(), lock_id: ret.view().index(w).token() })
        },
        final(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq,
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().retire_ready.view() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().retire_ready.view(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).write_owner_u() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).write_owner_u(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view() == (Container { owned_pgs: final(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().owned_pgs, ..old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view() }),
        final(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata(),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).view().uppertree_seq == old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().uppertree_seq,
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).view().retire_ready.view() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().retire_ready.view(),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).locking_thread() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).locking_thread(),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed(),
        final(krnl).ctn_mp.spec_index(child_ctn_ptr).view() == (Container { owned_pgs: final(krnl).ctn_mp.spec_index(child_ctn_ptr).view().owned_pgs, ..old(krnl).ctn_mp.spec_index(child_ctn_ptr).view() }),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).is_init() == old(krnl).prc_mp.spec_index(parent_prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view() == old(krnl).prc_mp.spec_index(parent_prc_ptr).view(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).control() == old(krnl).prc_mp.spec_index(parent_prc_ptr).control(),
        final(krnl).prc_mp.spec_index(parent_prc_ptr).view().uppertree_seq == old(krnl).prc_mp.spec_index(parent_prc_ptr).view().uppertree_seq,
        final(krnl).prc_mp.spec_index(child_prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(child_prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).is_init() == old(krnl).prc_mp.spec_index(child_prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).view() == old(krnl).prc_mp.spec_index(child_prc_ptr).view(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).control() == old(krnl).prc_mp.spec_index(child_prc_ptr).control(),
        final(krnl).prc_mp.spec_index(child_prc_ptr).view().uppertree_seq == old(krnl).prc_mp.spec_index(child_prc_ptr).view().uppertree_seq,
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited,
        current_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: caller_cpu_id }),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == set![thread_pg_ptr],
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view().is_empty(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_1g.view().is_empty(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k {
            source_range: *source_range, target_range: *source_range, shared: source_range.len,
            directory: final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_directory,
            origin: Share4kOrigin::NewContainer(NewContainerProgress { child_ctn: Some(child_ctn_ptr), ..record }),
        }),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k - 3 * source_range.len,
        final(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        final(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(final(lctx).thread_id(), source_pagetable_lock_perm.token()),
        child_pagetable_lock_perm.token() == final(krnl).pt_mp.spec_index(child_pagetable_ptr).locking_thread()->Write_lock_id,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view() == old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view(),
{
    hide(window_of);
    proof {
        assert(krnl.allc_4k_mp.dom().contains(child_allocator_4k_ptr)) by { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, child_ctn_ptr); };
        assert(lctx.page_lock_map().dom().contains(page_ptr2page_index(thread_pg_ptr)));
        assert(krnl.prc_mp.spec_index(parent_prc_ptr).view().pt_ptr == source_pagetable_ptr && krnl.prc_mp.spec_index(child_prc_ptr).view().pt_ptr == child_pagetable_ptr) by {
            process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, current_thrd_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, child_prc_ptr);
        };
        assert(!krnl.prc_mp.spec_index(parent_prc_ptr).view().zombie) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, current_thrd_ptr); };
        assert(krnl.pt_mp.spec_index(source_pagetable_ptr).view().higher.prc_ptr == parent_prc_ptr && krnl.pt_mp.spec_index(child_pagetable_ptr).view().higher.prc_ptr == child_prc_ptr) by {
            process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, parent_prc_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, child_prc_ptr);
        };
        assert(krnl.pt_mp.spec_index(child_pagetable_ptr).view().higher.kernel_l4_end == krnl.pt_mp.spec_index(source_pagetable_ptr).view().higher.kernel_l4_end) by {
            krnl.default_pagetable_wf_at(child_pagetable_ptr); krnl.default_pagetable_wf_at(source_pagetable_ptr);
        };
        assert({
            &&& share_4k_objects_k(*krnl, caller_cpu_id).source_thrd == current_thrd_ptr && share_4k_objects_k(*krnl, caller_cpu_id).quota_thrd == current_thrd_ptr
            &&& share_4k_objects_k(*krnl, caller_cpu_id).target == child_prc_ptr && share_4k_objects_k(*krnl, caller_cpu_id).target_ctn == child_ctn_ptr
            &&& share_4k_objects_k(*krnl, caller_cpu_id).transfer_source == Some(parent_ctn_ptr)
        }) by { reveal(share_4k_objects_k); };
    }
    let ghost origin = Share4kOrigin::NewContainer(NewContainerProgress { child_ctn: Some(child_ctn_ptr), ..record });
    let ghost build_k = *krnl;
    let ghost build_lctx = *lctx;
    let Tracked(child_window_perms) = build_new_child_structure(
        krnl, source_range, child_allocator_4k_ptr, current_thrd_ptr, child_prc_ptr, child_ctn_ptr, Some(parent_ctn_ptr), caller_cpu_id,
        source_pagetable_ptr, child_pagetable_ptr, Ghost(origin), Ghost(entry_k), Ghost(entry_lctx), Tracked(&mut *lctx), Tracked(&mut *steps),
        Tracked(current_thread_lock_perm), Tracked(child_pagetable_lock_perm), Tracked(Some(parent_container_lock_perm)), Tracked(Some(child_container_lock_perm)),
    );
    proof {
        new_container_write_owner_kept_by_lock_id(&build_k, &*krnl, &build_lctx, &*lctx, parent_ctn_ptr);
        assert(share_mapping_4k_range_owner_compatible(krnl, source_pagetable_ptr, parent_ctn_ptr, source_range)) by {
            process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, current_thrd_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, parent_prc_ptr);
            share_mapping_4k_range_owner_compatible_own_container(krnl, source_pagetable_ptr, parent_ctn_ptr, source_range);
        };
        assert(share_mapping_4k_range_owner_compatible(krnl, source_pagetable_ptr, child_ctn_ptr, source_range)) by { broadcast use vstd::seq_lib::lemma_seq_contains_after_push; };
    }
    let ghost shared_lctx = *lctx;
    let ghost shared_k = *krnl;
    share_mapping_4k_build_and_share(
        krnl, source_range, source_range, child_allocator_4k_ptr, current_thrd_ptr, current_thrd_ptr, current_thrd_ptr, child_prc_ptr,
        child_ctn_ptr, caller_cpu_id, source_pagetable_ptr, child_pagetable_ptr, true, Some(parent_ctn_ptr), Ghost(origin), Tracked(&mut *lctx),
        Tracked(&mut *steps), Tracked(current_thread_lock_perm), Tracked(current_thread_lock_perm), Tracked(source_pagetable_lock_perm),
        Tracked(child_pagetable_lock_perm), Tracked(Some(parent_container_lock_perm)), Tracked(Some(child_container_lock_perm)), Tracked(&child_window_perms),
    );
    proof { assert(shared_lctx.container_lock_map().dom().contains(parent_ctn_ptr)); new_container_write_owner_kept_by_lock_id(&shared_k, &*krnl, &shared_lctx, &*lctx, parent_ctn_ptr); }
    Tracked(child_window_perms)
}

/// A write-held, unmarked container whose held lock id is unchanged keeps its write owner: its lock id records that owner.
proof fn new_container_write_owner_kept_by_lock_id(pre: &KernelK, post: &KernelK, pre_lctx: &LocalContext, post_lctx: &LocalContext, ctn_ptr: RwLockContainerPtr)
    requires
        pre.inv(),
        post.inv(),
        typed_lock_maps_aligned(pre, pre_lctx),
        typed_lock_maps_aligned(post, post_lctx),
        typed_lock_map_contains_mode(pre_lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        post_lctx.container_lock_map() == pre_lctx.container_lock_map(),
        post_lctx.thread_id() == pre_lctx.thread_id(),
        !pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        !post.ctn_mp.spec_index(ctn_ptr).being_killed(),
        pre.ctn_mp.spec_index(ctn_ptr).write_owner_u() is Some,
        pre.ctn_mp.spec_index(ctn_ptr).write_owner_u()->Some_0 != LockOwnerId::None,
    ensures
        post.ctn_mp.spec_index(ctn_ptr).write_owner_u() == pre.ctn_mp.spec_index(ctn_ptr).write_owner_u(),
{
    container_objects_wf_implies_map_perms_wf(pre.ctn_mp); container_objects_wf_implies_map_perms_wf(post.ctn_mp);
    pre.ctn_mp.typed_lock_map_aligned_write_at(pre_lctx.container_lock_map(), pre_lctx.thread_id(), ctn_ptr);
    post.ctn_mp.typed_lock_map_aligned_write_at(post_lctx.container_lock_map(), post_lctx.thread_id(), ctn_ptr);
    pre.ctn_mp.perms_wf_implies_lock_id_by_key_at(ctn_ptr); post.ctn_mp.perms_wf_implies_lock_id_by_key_at(ctn_ptr);
}

/// Creates the child's root thread from the staged page and releases every held lock.
fn create_new_container_root_thread_and_unlock(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, caller_cpu_id: CpuId, parent_ctn_ptr: RwLockContainerPtr,
    child_ctn_ptr: RwLockContainerPtr, parent_prc_ptr: RwLockProcessPtr, child_prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr,
    source_pagetable_ptr: RwLockPageTableRoot, child_pagetable_ptr: RwLockPageTableRoot, child_sched_ptr: RwLockSchedulerPtr, thread_pg_ptr: PagePtr,
    endpoint: Option<RwLockEndpointPtr>, Tracked(parent_process_lock_perm): Tracked<LockPerm>, Tracked(child_process_lock_perm): Tracked<LockPerm>,
    Tracked(current_thread_lock_perm): Tracked<LockPerm>, Tracked(source_pagetable_lock_perm): Tracked<LockPerm>, Tracked(child_pagetable_lock_perm): Tracked<LockPerm>,
    Tracked(thread_page_lock_perm): Tracked<LockPerm>, Tracked(child_scheduler_lock_perm): Tracked<LockPerm>, Tracked(endpoint_lock_perm): Tracked<Option<LockPerm>>,
    initial_regs: &Registers, uses_fp: bool, source_range: &VaRange4k, Tracked(source_window_perms): Tracked<Map<WindowVa, LockPerm>>,
    Tracked(child_window_perms): Tracked<Map<WindowVa, LockPerm>>, Ghost(entry_k): Ghost<KernelK>, Ghost(entry_lctx): Ghost<LocalContext>,
) -> (new_thrd_ptr: RwLockThreadPtr)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view().pt_ptr == source_pagetable_ptr,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().pt_ptr == child_pagetable_ptr,
        index_valid(NUM_CPUS, caller_cpu_id),
        caller_cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[caller_cpu_id as int] is InStep,
        page_ptr_valid(thread_pg_ptr),
        parent_ctn_ptr != child_ctn_ptr,
        source_pagetable_ptr != child_pagetable_ptr,
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(thread_pg_ptr)],
        old(lctx).cpu_lock_map().dom() =~= set![caller_cpu_id],
        old(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr, child_ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr, child_prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        old(lctx).scheduler_lock_map().dom() =~= set![(child_sched_ptr, caller_cpu_id)],
        endpoint is None ==> old(lctx).endpoint_lock_map().dom().is_empty(),
        endpoint is Some ==> {
            let edp_ptr = endpoint->Some_0;
            let owner = old(krnl).edp_mp.spec_index(edp_ptr).view().owning_ctn;
            &&& old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr]
            &&& old(krnl).edp_mp.dom().contains(edp_ptr)
            &&& typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write)
            &&& !old(krnl).edp_mp.spec_index(edp_ptr).being_killed()
            &&& old(krnl).ctn_mp.dom().contains(owner)
            &&& owner == child_ctn_ptr || old(krnl).ctn_mp.spec_index(owner).view_ghost().subtree_set.view().contains(child_ctn_ptr)
            &&& endpoint_lock_perm is Some
            &&& endpoint_lock_perm->Some_0.state() is WriteLock
            &&& endpoint_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& endpoint_lock_perm->Some_0.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id
        },
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, child_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), caller_cpu_id, TypedLockMode::Write),
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        old(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), child_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed(),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().sched_ptr == child_sched_ptr,
        old(krnl).prc_mp.dom().contains(parent_prc_ptr),
        old(krnl).prc_mp.dom().contains(child_prc_ptr),
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        old(krnl).pt_mp.dom().contains(child_pagetable_ptr),
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Zombie,
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().owning_ctn == parent_ctn_ptr,
        parent_process_lock_perm.state() is WriteLock,
        parent_process_lock_perm.thread_id() == old(lctx).thread_id(),
        parent_process_lock_perm.token() == old(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(child_prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().state.view() is Creating,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata().view().owning_ctn == child_ctn_ptr,
        child_process_lock_perm.state() is WriteLock,
        child_process_lock_perm.thread_id() == old(lctx).thread_id(),
        child_process_lock_perm.token() == old(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: caller_cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == set![thread_pg_ptr],
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view().is_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_1g.view().is_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { origin: Share4kOrigin::NewContainer(..), .. }),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().state is Running,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 1,
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.token()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        child_pagetable_lock_perm.state() is WriteLock,
        child_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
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
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(thread_pg_ptr), TypedLockMode::Write),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().owning_ctn == child_ctn_ptr,
        thread_page_lock_perm.state() is WriteLock,
        thread_page_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().locking_thread()->Write_lock_id,
        old(krnl).sched_mp.dom().contains(child_sched_ptr),
        typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (child_sched_ptr, caller_cpu_id), TypedLockMode::Write),
        child_scheduler_lock_perm.state() is WriteLock,
        child_scheduler_lock_perm.thread_id() == old(lctx).thread_id(),
        child_scheduler_lock_perm.token() == old(krnl).sched_mp.spec_index(child_sched_ptr).shards.spec_index(caller_cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        new_container_holds_only_cpus_and_containers(*final(lctx)),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).lock_phase() is Release,
        kernel_new_thread_fields(old(krnl), final(krnl), child_prc_ptr, current_thrd_ptr, child_ctn_ptr, caller_cpu_id, new_thrd_ptr, *initial_regs, uses_fp, endpoint, None),
        final(krnl).pt_lower.view() =~= old(krnl).pt_lower.view().insert(source_pagetable_ptr, final(krnl).pt_lower.view().spec_index(source_pagetable_ptr)) .insert(child_pagetable_ptr, final(krnl).pt_lower.view().spec_index(child_pagetable_ptr)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks, *source_range),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks, *source_range),
        final(krnl).cpu_op == old(krnl).cpu_op,
        final(krnl).cpu_arr == old(krnl).cpu_arr,
        forall|p: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(p)]
            old(krnl).ctn_mp.dom().contains(p) ==> {
                &&& final(krnl).ctn_mp.spec_index(p).being_killed() == old(krnl).ctn_mp.spec_index(p).being_killed()
                &&& final(krnl).ctn_mp.spec_index(p).view() == old(krnl).ctn_mp.spec_index(p).view()
                &&& final(krnl).ctn_mp.spec_index(p).view_rodata() == old(krnl).ctn_mp.spec_index(p).view_rodata()
                &&& final(krnl).ctn_mp.spec_index(p).locking_thread() == old(krnl).ctn_mp.spec_index(p).locking_thread()
                &&& final(krnl).ctn_mp.spec_index(p).write_owner_u() == old(krnl).ctn_mp.spec_index(p).write_owner_u()
            },
        forall|p: RwLockProcessPtr| #![trigger final(krnl).prc_mp.spec_index(p)]
            old(krnl).prc_mp.dom().contains(p) ==> if p == child_prc_ptr || p == parent_prc_ptr { final(krnl).prc_mp.spec_index(p).locking_thread() is None }
                else { final(krnl).prc_mp.spec_index(p).locking_thread() == old(krnl).prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger final(krnl).thrd_mp.spec_index(p)]
            old(krnl).thrd_mp.dom().contains(p) ==> if p == current_thrd_ptr { final(krnl).thrd_mp.spec_index(p).locking_thread() is None }
                else { final(krnl).thrd_mp.spec_index(p).locking_thread() == old(krnl).thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger final(krnl).edp_mp.spec_index(p)]
            old(krnl).edp_mp.dom().contains(p) ==> if endpoint == Some(p) { final(krnl).edp_mp.spec_index(p).locking_thread() is None }
                else { final(krnl).edp_mp.spec_index(p).locking_thread() == old(krnl).edp_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger final(krnl).pt_mp.spec_index(p)]
            old(krnl).pt_mp.dom().contains(p) ==> if p == child_pagetable_ptr { final(krnl).pt_mp.spec_index(p).locking_thread() is None }
                else if p == source_pagetable_ptr {
                    final(krnl).pt_mp.spec_index(p).locking_thread() == if old(krnl).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(caller_cpu_id).dom().is_empty() { RwLockState::None }
                        else { RwLockState::Read { reader_mp: old(krnl).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(caller_cpu_id) } }
                }
                else { final(krnl).pt_mp.spec_index(p).locking_thread() == old(krnl).pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger final(krnl).it_mp.spec_index(p)]
            old(krnl).it_mp.dom().contains(p) ==> final(krnl).it_mp.spec_index(p).locking_thread() == old(krnl).it_mp.spec_index(p).locking_thread(),
        final(krnl).thrd_mp.spec_index(new_thrd_ptr).locking_thread() is None,
{
    hide(Set::is_empty);
    proof {
        assert(!krnl.thrd_mp.dom().contains(thread_pg_ptr)) by { thread_pages_wf_page_at(krnl.thrd_mp, krnl.pg_arr, thread_pg_ptr); };
        assert(krnl.ctn_mp.spec_index(parent_ctn_ptr).view_ghost().owned_prcs.view().contains(parent_prc_ptr)
            && krnl.ctn_mp.spec_index(child_ctn_ptr).view_ghost().owned_prcs.view().contains(child_prc_ptr)) by {
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, parent_prc_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, child_prc_ptr);
        };
    }
    let (new_thrd_ptr, Tracked(new_thread_lock_perm)) = create_thread_from_staged_page_merged(
        krnl, thread_pg_ptr, child_prc_ptr, current_thrd_ptr, child_ctn_ptr, child_sched_ptr, caller_cpu_id, Tracked(&mut *lctx),
        Tracked(&thread_page_lock_perm), Tracked(&child_process_lock_perm), Tracked(&current_thread_lock_perm),
        Tracked(&child_scheduler_lock_perm), initial_regs, uses_fp,
    );
    let ghost mid_k = *krnl;
    release_new_container_root_thread_locks_and_attach_endpoint(
        krnl, Tracked(&mut *lctx), caller_cpu_id, parent_ctn_ptr, child_ctn_ptr, parent_prc_ptr, child_prc_ptr, current_thrd_ptr, new_thrd_ptr,
        source_pagetable_ptr, child_pagetable_ptr, child_sched_ptr, endpoint, Tracked(parent_process_lock_perm), Tracked(child_process_lock_perm), Tracked(current_thread_lock_perm),
        Tracked(new_thread_lock_perm), Tracked(thread_page_lock_perm), Tracked(child_scheduler_lock_perm), Tracked(endpoint_lock_perm),
        Tracked(source_pagetable_lock_perm), Tracked(child_pagetable_lock_perm), source_range, Tracked(source_window_perms), Tracked(child_window_perms), Ghost(entry_k),
        Ghost(entry_lctx),
    );
    proof {
        assert(create_new_container_root_thread_and_unlock_eof_transition_framing(*old(krnl), mid_k, *krnl, child_prc_ptr, current_thrd_ptr, child_ctn_ptr, caller_cpu_id, new_thrd_ptr, *initial_regs, uses_fp, endpoint)) by {
            reveal(create_new_container_root_thread_and_unlock_eof_transition_framing);
        };
        create_new_container_root_thread_and_unlock_eof(*old(krnl), mid_k, *krnl, child_prc_ptr, current_thrd_ptr, child_ctn_ptr, caller_cpu_id, new_thrd_ptr, *initial_regs, uses_fp, endpoint);
    }
    new_thrd_ptr
}

/// Creates the child's root thread from the staged page, releases every held lock,
/// and closes the new-thread step.
pub(super) fn create_new_container_root_thread_and_finish(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, caller_cpu_id: CpuId,
    parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr, parent_prc_ptr: RwLockProcessPtr,
    child_prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, source_pagetable_ptr: RwLockPageTableRoot,
    child_pagetable_ptr: RwLockPageTableRoot, child_sched_ptr: RwLockSchedulerPtr, thread_pg_ptr: PagePtr, endpoint: Option<RwLockEndpointPtr>,
    edp_idx: EndpointIdx, caller_cpu_lock_perm: Tracked<LockPerm>, parent_container_lock_perm: Tracked<LockPerm>,
    child_container_lock_perm: Tracked<LockPerm>, parent_process_lock_perm: Tracked<LockPerm>, child_process_lock_perm: Tracked<LockPerm>,
    current_thread_lock_perm: Tracked<LockPerm>, source_pagetable_lock_perm: Tracked<LockPerm>, child_pagetable_lock_perm: Tracked<LockPerm>,
    thread_page_lock_perm: Tracked<LockPerm>, endpoint_lock_perm: Tracked<Option<LockPerm>>, initial_regs: &Registers, uses_fp: bool, source_range: &VaRange4k,
    Tracked(source_window_perms): Tracked<Map<WindowVa, LockPerm>>, Tracked(child_window_perms): Tracked<Map<WindowVa, LockPerm>>, Ghost(entry_k): Ghost<KernelK>,
    Ghost(entry_lctx): Ghost<LocalContext>,
) -> (new_thrd_ptr: RwLockThreadPtr)
    requires
        old(steps).snapshot_k() == *old(krnl),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view().pt_ptr == source_pagetable_ptr,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().pt_ptr == child_pagetable_ptr,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().it_ptr is None,
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
        old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
        old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
        old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        index_valid(NUM_CPUS, caller_cpu_id),
        caller_cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[caller_cpu_id as int] is InStep,
        page_ptr_valid(thread_pg_ptr),
        parent_ctn_ptr != child_ctn_ptr,
        source_pagetable_ptr != child_pagetable_ptr,
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(thread_pg_ptr)],
        old(lctx).cpu_lock_map().dom() =~= set![caller_cpu_id],
        old(lctx).container_lock_map().dom() =~= set![parent_ctn_ptr, child_ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![parent_prc_ptr, child_prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        endpoint is None ==> old(lctx).endpoint_lock_map().dom().is_empty(),
        endpoint is Some ==> {
            let edp_ptr = endpoint->Some_0;
            &&& edp_idx_valid(edp_idx)
            &&& old(lctx).endpoint_lock_map().dom() =~= set![edp_ptr]
            &&& old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.wf()
            &&& old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == endpoint
            &&& old(krnl).edp_mp.dom().contains(edp_ptr)
            &&& old(krnl).edp_mp.spec_index(edp_ptr).is_init()
            &&& typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write)
            &&& !old(krnl).edp_mp.spec_index(edp_ptr).being_killed()
            &&& endpoint_lock_perm.view() is Some
            &&& endpoint_lock_perm.view()->Some_0.state() is WriteLock
            &&& endpoint_lock_perm.view()->Some_0.thread_id() == old(lctx).thread_id()
            &&& endpoint_lock_perm.view()->Some_0.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id
        },
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, child_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), caller_cpu_id, TypedLockMode::Write),
        !(old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().state is Off),
        caller_cpu_lock_perm.view().state() is WriteLock,
        caller_cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
        caller_cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(caller_cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(child_ctn_ptr),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().parent == Some(parent_ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), child_ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(parent_ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(child_ctn_ptr).being_killed(),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().sched_ptr == child_sched_ptr,
        old(krnl).ctn_mp.dom().contains(parent_ctn_ptr),
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().uppertree_seq.view() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq.view().push(parent_ctn_ptr),
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().children.view().len() > 0,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).view().children.view().last() == child_ctn_ptr,
        old(krnl).ctn_mp.spec_index(parent_ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth)),
        parent_container_lock_perm.view().state() is WriteLock,
        parent_container_lock_perm.view().thread_id() == old(lctx).thread_id(),
        parent_container_lock_perm.view().token() == old(krnl).ctn_mp.spec_index(parent_ctn_ptr).locking_thread()->Write_lock_id,
        child_container_lock_perm.view().state() is WriteLock,
        child_container_lock_perm.view().thread_id() == old(lctx).thread_id(),
        child_container_lock_perm.view().token() == old(krnl).ctn_mp.spec_index(child_ctn_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(parent_prc_ptr).view().state.view() is Zombie,
        old(krnl).prc_mp.spec_index(parent_prc_ptr).view_rodata().view().owning_ctn == parent_ctn_ptr,
        parent_process_lock_perm.view().state() is WriteLock,
        parent_process_lock_perm.view().thread_id() == old(lctx).thread_id(),
        parent_process_lock_perm.view().token() == old(krnl).prc_mp.spec_index(parent_prc_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(child_prc_ptr).being_killed(),
        !old(krnl).prc_mp.spec_index(child_prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view().state.view() is Creating,
        old(krnl).prc_mp.spec_index(child_prc_ptr).view_rodata().view().owning_ctn == child_ctn_ptr,
        child_process_lock_perm.view().state() is WriteLock,
        child_process_lock_perm.view().thread_id() == old(lctx).thread_id(),
        child_process_lock_perm.view().token() == old(krnl).prc_mp.spec_index(child_prc_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: caller_cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == set![thread_pg_ptr],
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view().is_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_1g.view().is_empty(),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { source_range: r, shared, origin, .. })
            && r == *source_range && shared == source_range.len && origin is NewContainer && origin->NewContainer_0.range == *source_range && origin->NewContainer_0.child_ctn == Some(child_ctn_ptr) && origin->NewContainer_0.regs == *initial_regs && origin->NewContainer_0.uses_fp == uses_fp
            && origin->NewContainer_0.edp_idx == if endpoint is Some { Some(edp_idx) } else { None },
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr,
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).cpu_arr.spec_index(caller_cpu_id).view().view().view().state is Running,
        old(krnl).ctn_mp.spec_index(child_ctn_ptr).view().root_prc == child_prc_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 1,
        current_thread_lock_perm.view().state() is WriteLock,
        current_thread_lock_perm.view().thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.view().token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        source_pagetable_lock_perm.view().state() is ReadLock,
        source_pagetable_lock_perm.view().thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.view().token()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        child_pagetable_lock_perm.view().state() is WriteLock,
        child_pagetable_lock_perm.view().thread_id() == old(lctx).thread_id(),
        child_pagetable_lock_perm.view().token() == old(krnl).pt_mp.spec_index(child_pagetable_ptr).locking_thread()->Write_lock_id,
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
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(thread_pg_ptr), TypedLockMode::Write),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().view().owning_ctn == child_ctn_ptr,
        thread_page_lock_perm.view().state() is WriteLock,
        thread_page_lock_perm.view().thread_id() == old(lctx).thread_id(),
        thread_page_lock_perm.view().token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(thread_pg_ptr)).view().locking_thread()->Write_lock_id,
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view().len() == old(steps).view().len() + 3,
        final(steps).view().subrange(0, old(steps).view().len() as int) == old(steps).view(),
        final(steps).view().last().new_u == kernel_k_to_kernel_u(*final(krnl)),
        new_container_exit_step_pre(final(steps).view()[old(steps).view().len() as int].old_u, caller_cpu_id),
        new_container_exit_step(final(steps).view()[old(steps).view().len() as int].old_u, final(steps).view()[old(steps).view().len() as int].new_u, caller_cpu_id),
        new_container_child_release_step_pre(final(steps).view()[old(steps).view().len() as int + 1].old_u, caller_cpu_id),
        new_container_child_release_step(final(steps).view()[old(steps).view().len() as int + 1].old_u, final(steps).view()[old(steps).view().len() as int + 1].new_u, caller_cpu_id),
        container_release_step_pre(final(steps).view()[old(steps).view().len() as int + 2].old_u, caller_cpu_id),
        container_release_step(final(steps).view()[old(steps).view().len() as int + 2].old_u, final(steps).view()[old(steps).view().len() as int + 2].new_u, caller_cpu_id),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
{
    proof { assert(krnl.sched_mp.dom().contains(child_sched_ptr)) by { container_scheduler_wf_container_at(krnl.ctn_mp, krnl.sched_mp, child_ctn_ptr); }; }
    let child_scheduler_lock_perm = krnl.wlock_scheduler_shard(child_sched_ptr, caller_cpu_id, Tracked(&mut *lctx));
    proof {
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        let released_k = *krnl;
        krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
        assert(steps.view() == old(steps).view()) by { kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), &released_k); };
    }
    let ghost finish_lctx = *lctx;
    proof {
        if let Some(edp_ptr) = endpoint {
            let owner = krnl.edp_mp.spec_index(edp_ptr).view().owning_ctn;
            let parent_upper = krnl.ctn_mp.spec_index(parent_ctn_ptr).view().uppertree_seq.view();
            assert(krnl.ctn_mp.dom().contains(owner)) by { container_endpoint_wf_endpoint_at(krnl.ctn_mp, krnl.edp_mp, edp_ptr); };
            assert(owner == child_ctn_ptr || krnl.ctn_mp.spec_index(owner).view_ghost().subtree_set.view().contains(child_ctn_ptr)) by {
                container_thread_endpoint_wf_at(krnl.ctn_mp, krnl.thrd_mp, krnl.edp_mp, current_thrd_ptr, edp_idx);
                container_subtree_set_wf_uppertree_seq_wf_at(krnl.rt_ctn, krnl.ctn_mp, owner, parent_ctn_ptr); container_subtree_set_wf_uppertree_seq_wf_at(krnl.rt_ctn, krnl.ctn_mp, owner, child_ctn_ptr);
                vstd::seq_lib::lemma_seq_contains_after_push(parent_upper, parent_ctn_ptr, owner);
            };
        }
    }
    let ghost finish_k = *krnl;
    proof {
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, caller_cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, caller_cpu_id);
        assert(krnl.cpu_arr.spec_index(caller_cpu_id).value.wlocked_by_thread(caller_cpu_id)) by { reveal(LockedArray::typed_lock_map_aligned); };
        krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), parent_ctn_ptr);
        krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), child_ctn_ptr);
    }
    let new_thrd_ptr = create_new_container_root_thread_and_unlock(
        krnl, Tracked(&mut *lctx), caller_cpu_id, parent_ctn_ptr, child_ctn_ptr, parent_prc_ptr, child_prc_ptr, current_thrd_ptr,
        source_pagetable_ptr, child_pagetable_ptr, child_sched_ptr, thread_pg_ptr, endpoint, parent_process_lock_perm, child_process_lock_perm, current_thread_lock_perm,
        source_pagetable_lock_perm, child_pagetable_lock_perm, thread_page_lock_perm, child_scheduler_lock_perm, endpoint_lock_perm, initial_regs, uses_fp, source_range,
        Tracked(source_window_perms), Tracked(child_window_perms), Ghost(entry_k), Ghost(entry_lctx),
    );
    // The finish step ends with the cpu and both containers still held; each container is then released first in a section of
    // its own, the child, then the parent with the cpu.
    proof {
        new_container_finish_step_from_k(&finish_k, &*krnl, &finish_lctx, caller_cpu_id, parent_ctn_ptr, child_ctn_ptr, parent_prc_ptr, child_prc_ptr,
            current_thrd_ptr, source_pagetable_ptr, child_pagetable_ptr, new_thrd_ptr, endpoint, edp_idx, initial_regs, uses_fp, *source_range);
        let finished_lctx = *lctx;
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        lctx_no_thread_locks_implies_cpu_thread_not_wlocked(&*krnl, &*lctx);
        assert(finished_lctx.container_lock_map().dom().contains(child_ctn_ptr) && finished_lctx.container_lock_map().dom().contains(parent_ctn_ptr) && finished_lctx.cpu_lock_map().dom().contains(caller_cpu_id));
    }
    let ghost child_k = *krnl;
    proof {
        container_objects_wf_at(krnl.ctn_mp, child_ctn_ptr); container_process_wf_root_at(krnl.ctn_mp, krnl.prc_mp, child_ctn_ptr);
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.ctn_mp.spec_index(child_ctn_ptr).view().root_prc);
        process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, caller_cpu_id);
    }
    krnl.wunlock_container(child_ctn_ptr, Tracked(&mut *lctx), child_container_lock_perm);
    proof {
        new_container_child_release_step_from_k(&child_k, &*krnl, caller_cpu_id, parent_prc_ptr, parent_ctn_ptr, child_ctn_ptr);
        let released_lctx = *lctx;
        krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
        assert(released_lctx.container_lock_map().dom().contains(parent_ctn_ptr) && released_lctx.cpu_lock_map().dom().contains(caller_cpu_id));
    }
    let ghost release_k = *krnl;
    proof { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, caller_cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, parent_prc_ptr); }
    krnl.wunlock_container(parent_ctn_ptr, Tracked(&mut *lctx), parent_container_lock_perm);
    krnl.wunlock_own_cpu(caller_cpu_id, Tracked(&mut *lctx), caller_cpu_lock_perm);
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&release_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&release_k, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(kernel_endpoint_nonlock_fields_unchanged(release_k.edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
        steps.end_kernel_step_container_released(&*krnl, &*lctx, caller_cpu_id, parent_ctn_ptr);
    }
    new_thrd_ptr
}

/// The finish section from `pre` to `krnl`, which created the child's root thread and released every lock but the cpu and the
/// two containers, is the finish step on their user views, and changes the user view.
proof fn new_container_finish_step_from_k(
    pre: &KernelK, krnl: &KernelK, finish_lctx: &LocalContext, caller_cpu_id: CpuId,
    parent_ctn_ptr: RwLockContainerPtr, child_ctn_ptr: RwLockContainerPtr, parent_prc_ptr: RwLockProcessPtr, child_prc_ptr: RwLockProcessPtr,
    current_thrd_ptr: RwLockThreadPtr, source_pagetable_ptr: RwLockPageTableRoot, child_pagetable_ptr: RwLockPageTableRoot, new_thrd_ptr: RwLockThreadPtr,
    endpoint: Option<RwLockEndpointPtr>, edp_idx: EndpointIdx, initial_regs: &Registers, uses_fp: bool, source_range: VaRange4k,
)
    requires
        krnl.inv(),
        krnl.pt_lower.view() =~= (*pre).pt_lower.view().insert(source_pagetable_ptr, krnl.pt_lower.view().spec_index(source_pagetable_ptr)) .insert(child_pagetable_ptr, krnl.pt_lower.view().spec_index(child_pagetable_ptr)),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable((*pre).pt_mp, (*pre).pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks, source_range),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks
            == pagetable_window_locks_after_unlocking_range(whole_pagetable((*pre).pt_mp, (*pre).pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks, source_range),
        (*pre).inv(),
        (*pre).cpu_op.view().view()[caller_cpu_id as int] is InStep,
        index_valid(NUM_CPUS, caller_cpu_id),
        finish_lctx.cpu_id() == caller_cpu_id,
        parent_ctn_ptr != child_ctn_ptr,
        parent_prc_ptr != child_prc_ptr,
        typed_lock_maps_aligned(pre, finish_lctx),
        typed_lock_map_contains_mode(finish_lctx.cpu_lock_map(), caller_cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(finish_lctx.container_lock_map(), parent_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(finish_lctx.container_lock_map(), child_ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(finish_lctx.process_lock_map(), parent_prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(finish_lctx.process_lock_map(), child_prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(finish_lctx.thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(finish_lctx.pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(finish_lctx.pagetable_lock_map(), child_pagetable_ptr, TypedLockMode::Write),
        endpoint matches Some(e) ==> (*pre).edp_mp.dom().contains(e) && typed_lock_map_contains_mode(finish_lctx.endpoint_lock_map(), e, TypedLockMode::Write),
        (*pre).prc_mp.spec_index(parent_prc_ptr).view().pt_ptr == source_pagetable_ptr,
        (*pre).prc_mp.spec_index(child_prc_ptr).view().pt_ptr == child_pagetable_ptr,
        (*pre).thrd_mp.dom().contains(current_thrd_ptr),
        (*pre).ctn_mp.dom().contains(parent_ctn_ptr),
        (*pre).ctn_mp.dom().contains(child_ctn_ptr),
        (*pre).prc_mp.dom().contains(child_prc_ptr),
        !(*pre).prc_mp.spec_index(child_prc_ptr).view().zombie,
        (*pre).prc_mp.spec_index(child_prc_ptr).view().it_ptr is None,
        (*pre).prc_mp.spec_index(child_prc_ptr).view_rodata().view().owning_ctn == child_ctn_ptr,
        (*pre).ctn_mp.spec_index(child_ctn_ptr).view().root_prc == child_prc_ptr,
        (*pre).ctn_mp.spec_index(child_ctn_ptr).view_rodata().view().parent == Some(parent_ctn_ptr),
        (*pre).cpu_arr.spec_index(caller_cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        (*pre).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: caller_cpu_id }),
        (*pre).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr,
        (*pre).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr,
        (*pre).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { source_range: r, shared, origin, .. })
            && r == source_range && shared == source_range.len && origin is NewContainer && origin->NewContainer_0.range == source_range && origin->NewContainer_0.child_ctn == Some(child_ctn_ptr) && origin->NewContainer_0.regs == *initial_regs && origin->NewContainer_0.uses_fp == uses_fp
            && origin->NewContainer_0.edp_idx == if endpoint is Some { Some(edp_idx) } else { None },
        endpoint is Some ==> edp_idx_valid(edp_idx) && (*pre).thrd_mp.spec_index(current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx) == endpoint,
        kernel_new_thread_fields(&(*pre), krnl, child_prc_ptr, current_thrd_ptr, child_ctn_ptr, caller_cpu_id, new_thrd_ptr, *initial_regs, uses_fp, endpoint, None),
        krnl.cpu_op == (*pre).cpu_op,
        krnl.cpu_arr == (*pre).cpu_arr,
        forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)]
            (*pre).ctn_mp.dom().contains(p) ==> {
                &&& krnl.ctn_mp.spec_index(p).locking_thread() == (*pre).ctn_mp.spec_index(p).locking_thread()
                &&& krnl.ctn_mp.spec_index(p).write_owner_u() == (*pre).ctn_mp.spec_index(p).write_owner_u()
            },
        forall|p: RwLockProcessPtr| #![trigger krnl.prc_mp.spec_index(p)]
            (*pre).prc_mp.dom().contains(p) ==> if p == child_prc_ptr || p == parent_prc_ptr { krnl.prc_mp.spec_index(p).locking_thread() is None }
                else { krnl.prc_mp.spec_index(p).locking_thread() == (*pre).prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger krnl.thrd_mp.spec_index(p)]
            (*pre).thrd_mp.dom().contains(p) ==> if p == current_thrd_ptr { krnl.thrd_mp.spec_index(p).locking_thread() is None }
                else { krnl.thrd_mp.spec_index(p).locking_thread() == (*pre).thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger krnl.edp_mp.spec_index(p)]
            (*pre).edp_mp.dom().contains(p) ==> if endpoint == Some(p) { krnl.edp_mp.spec_index(p).locking_thread() is None }
                else { krnl.edp_mp.spec_index(p).locking_thread() == (*pre).edp_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger krnl.pt_mp.spec_index(p)]
            (*pre).pt_mp.dom().contains(p) ==> if p == child_pagetable_ptr { krnl.pt_mp.spec_index(p).locking_thread() is None }
                else if p == source_pagetable_ptr {
                    krnl.pt_mp.spec_index(p).locking_thread() == if (*pre).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(caller_cpu_id).dom().is_empty() { RwLockState::None }
                        else { RwLockState::Read { reader_mp: (*pre).pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(caller_cpu_id) } }
                }
                else { krnl.pt_mp.spec_index(p).locking_thread() == (*pre).pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger krnl.it_mp.spec_index(p)]
            (*pre).it_mp.dom().contains(p) ==> krnl.it_mp.spec_index(p).locking_thread() == (*pre).it_mp.spec_index(p).locking_thread(),
        krnl.thrd_mp.spec_index(new_thrd_ptr).locking_thread() is None,
    ensures
        new_container_exit_step_pre(kernel_k_to_kernel_u(*pre), caller_cpu_id),
        new_container_exit_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*krnl), caller_cpu_id),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*krnl),
{
    let pre = *pre;
    assert(kernel_k_to_kernel_u(pre) != kernel_k_to_kernel_u(*krnl)) by {
        reveal(kernel_new_thread_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    };
    {
        {
            new_container_exit_step_pre_from_k(&pre, finish_lctx, caller_cpu_id, parent_prc_ptr, current_thrd_ptr, parent_ctn_ptr, child_ctn_ptr, child_prc_ptr, endpoint);
            process_thread_wf_thread_at(pre.prc_mp, pre.thrd_mp, current_thrd_ptr); pre.pt_mp.typed_lock_map_aligned_read_at(finish_lctx.pagetable_lock_map(), finish_lctx.thread_id(), source_pagetable_ptr);
            kernel_new_thread_fields_and_parent_unlocks_source_runlocked_implies_u_step(&pre, krnl, caller_cpu_id, child_prc_ptr, current_thrd_ptr, child_ctn_ptr,
                new_thrd_ptr, *initial_regs, uses_fp, endpoint, parent_prc_ptr);
            new_container_exit_step_from_u(kernel_k_to_kernel_u(pre), kernel_k_to_kernel_u(*krnl), caller_cpu_id, parent_prc_ptr, current_thrd_ptr, parent_ctn_ptr,
                child_ctn_ptr, child_prc_ptr, new_thrd_ptr, endpoint, *initial_regs, uses_fp,
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks, whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable_ptr).lower.pt_window_locks,
                whole_pagetable(pre.pt_mp, pre.pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks, whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), child_pagetable_ptr).lower.pt_window_locks);
        }
    }
}
}
