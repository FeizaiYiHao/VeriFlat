use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_destroy_spec::thread_exit_destroy_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_destroy_eof::thread_exit_destroy_eof;

verus! {
/// Destroy the running exiting thread while every lock of the exit step is held: `cpu_id` goes idle on the default
/// page table, the thread's frame moves from the cpu's trap-frame slot back into the thread page, the process drops the
/// thread and absorbs its quotas, a zombie releases its PCID to the container's PCID allocator `pcid_allc_ptr`, a zombie
/// root process (`root`) makes the container a zombie, the containers drop the thread, and the thread's page returns to shard `cpu_id` of the 4K allocator `allc_ptr` of its owner `owner`, whose quota
/// grows by one. Returns whether the process became a zombie.
pub(super) fn thread_exit_destroy_remove_thread(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr,
    pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, last: bool, last_holder: bool,
    Tracked(cpu_lock_perm): Tracked<&LockPerm>, Tracked(container_lock_perm): Tracked<&Option<LockPerm>>, Tracked(process_lock_perm): Tracked<&LockPerm>,
    Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(page_lock_perm): Tracked<&LockPerm>, Tracked(cache_lock_perm): Tracked<&LockPerm>,
    Tracked(quota_lock_perm): Tracked<&LockPerm>, Tracked(needflush_lock_perm): Tracked<&LockPerm>, Tracked(counter_lock_perm): Tracked<&Option<LockPerm>>,
    Tracked(pcid_allocator_lock_perm): Tracked<&Option<LockPerm>>, root: bool,
) -> (zombie: bool)
    requires
        root == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        page_ptr_valid(thrd_ptr),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= if root { set![ctn_ptr] } else { Set::empty() },
        old(lctx).process_lock_map().dom() =~= set![prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(thrd_ptr)],
        old(lctx).allocator_cache_4k_lock_map().dom() =~= set![(allc_ptr, cpu_id)],
        old(lctx).allocator_quota_4k_lock_map().dom() =~= set![allc_ptr],
        old(lctx).pcid_needflush_lock_map().dom() =~= set![(cpu_id, KERNEL_DEFAULT_PCID)],
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom() =~= if old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1 { set![(pcid_counters_table_ptr, pcid)] } else { Set::empty() },
        old(lctx).pcid_allocator_lock_map().dom() =~= if last_holder { set![pcid_allc_ptr] } else { Set::empty() },
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1 ==> old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied,
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() != 1 ==> old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        root ==> {
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write)
            &&& container_lock_perm is Some && container_lock_perm->Some_0.state() is WriteLock && container_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& container_lock_perm->Some_0.token() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id
        },
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        process_lock_perm.state() is WriteLock,
        process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        progress_peer_of(old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()) is None,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(thrd_ptr), TypedLockMode::Write),
        page_lock_perm.state() is WriteLock,
        page_lock_perm.thread_id() == old(lctx).thread_id(),
        page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        cache_lock_perm.state() is WriteLock,
        cache_lock_perm.thread_id() == old(lctx).thread_id(),
        cache_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write),
        quota_lock_perm.state() is WriteLock,
        quota_lock_perm.thread_id() == old(lctx).thread_id(),
        quota_lock_perm.token() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, KERNEL_DEFAULT_PCID), TypedLockMode::Write),
        needflush_lock_perm.state() is WriteLock,
        needflush_lock_perm.thread_id() == old(lctx).thread_id(),
        needflush_lock_perm.token() == old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1 ==> pcid_allc_ptr == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr,
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1 ==> {
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == 0
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m == 0
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == 0
            &&& old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k == 0
            &&& old(krnl).prc_mp.spec_index(prc_ptr).view().quota_2m == 0
            &&& old(krnl).prc_mp.spec_index(prc_ptr).view().quota_1g == 0
        },
        pcid == old(krnl).prc_mp.spec_index(prc_ptr).view().pcid,
        pcid_counters_table_ptr == pcid_counters_ptr(pcid_allc_ptr),
        last == (old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1),
        last_holder == (last && old(krnl).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().count == 1),
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1 ==> {
            &&& old(krnl).pcid_counters_mp.dom().contains(pcid_counters_table_ptr)
            &&& pcid_valid(pcid)
            &&& old(krnl).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view().holders.view().contains(prc_ptr)
            &&& typed_lock_map_contains_mode(old(lctx).pcid_counter_lock_map(), (pcid_counters_table_ptr, pcid), TypedLockMode::Write)
            &&& counter_lock_perm is Some
            &&& counter_lock_perm->Some_0.state() is WriteLock
            &&& counter_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& counter_lock_perm->Some_0.token() == old(krnl).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread()->Write_lock_id
        },
        last_holder ==> {
            &&& typed_lock_map_contains_mode(old(lctx).pcid_allocator_lock_map(), pcid_allc_ptr, TypedLockMode::Write)
            &&& pcid_allocator_lock_perm is Some
            &&& pcid_allocator_lock_perm->Some_0.state() is WriteLock
            &&& pcid_allocator_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& pcid_allocator_lock_perm->Some_0.token() == old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread()->Write_lock_id
        },
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        root ==> !old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed(),
        !old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().callee is None,
        forall|j: int| #![trigger old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j)]
            0 <= j < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(krnl).thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view().spec_index(j) is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().owning_ctn == owner,
        old(krnl).ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().len() < ALLOCATOR_MAX_WATERMARK,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(krnl).cpu_op == old(krnl).cpu_op,
        thread_exit_destroy_eof_transition_framing(*old(krnl), *final(krnl), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr(), old(krnl).pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().free_list_node_storage.addr()),
        zombie == (old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1),
        final(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        final(lctx).container_lock_map().dom() =~= if root { set![ctn_ptr] } else { Set::empty() },
        final(lctx).process_lock_map().dom() =~= set![prc_ptr],
        final(lctx).thread_lock_map().dom().is_empty(),
        final(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(thrd_ptr)],
        final(lctx).allocator_cache_4k_lock_map().dom() =~= set![(allc_ptr, cpu_id)],
        final(lctx).allocator_quota_4k_lock_map().dom() =~= set![allc_ptr],
        final(lctx).pcid_needflush_lock_map().dom() =~= set![(cpu_id, KERNEL_DEFAULT_PCID)],
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map().dom() =~= if last_holder { set![pcid_allc_ptr] } else { Set::empty() },
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        final(lctx).endpoint_lock_map().dom().is_empty(),
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).pagetable_lock_map().dom().is_empty(),
        final(lctx).pagetable_window_lock_map().dom().is_empty(),
        final(lctx).iommu_table_lock_map().dom().is_empty(),
        final(lctx).iommu_root_table_lock_map().dom().is_empty(),
        final(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        root ==> typed_lock_map_contains_mode(final(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).page_lock_map(), page_ptr2page_index(thrd_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).allocator_cache_4k_lock_map(), (allc_ptr, cpu_id), TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).allocator_quota_4k_lock_map(), allc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).pcid_needflush_lock_map(), (cpu_id, KERNEL_DEFAULT_PCID), TypedLockMode::Write),
        last_holder ==> typed_lock_map_contains_mode(final(lctx).pcid_allocator_lock_map(), pcid_allc_ptr, TypedLockMode::Write),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == KERNEL_DEFAULT_PCID,
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, KERNEL_DEFAULT_PCID),
        final(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() == old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread(),
        final(krnl).ctn_mp.dom() == old(krnl).ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)] old(krnl).ctn_mp.dom().contains(c)
            ==> final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread() && final(krnl).ctn_mp.spec_index(c).write_owner_u() == old(krnl).ctn_mp.spec_index(c).write_owner_u(),
        root ==> !final(krnl).ctn_mp.spec_index(ctn_ptr).being_killed(),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr),
        final(krnl).prc_mp.dom() == old(krnl).prc_mp.dom(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        !final(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        final(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running || final(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie,
        final(krnl).pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().locking_thread() == old(krnl).pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().locking_thread(),
        final(krnl).allc_4k_mp.dom().contains(allc_ptr),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread() == old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread(),
        final(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread() == old(krnl).allc_4k_mp.spec_index(allc_ptr).quota.locking_thread(),
        zombie ==> final(krnl).pcid_counters_mp.dom().contains(pcid_counters_table_ptr),
        zombie ==> final(krnl).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread()
            == old(krnl).pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().locking_thread(),
        last_holder ==> final(krnl).pcid_allc_mp.dom().contains(pcid_allc_ptr),
        last_holder ==> final(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread() == old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).locking_thread(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().quota_4k + old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k <= usize::MAX,
        old(krnl).prc_mp.spec_index(prc_ptr).view().quota_2m + old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_2m <= usize::MAX,
        old(krnl).prc_mp.spec_index(prc_ptr).view().quota_1g + old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g <= usize::MAX,
        old(krnl).ctn_mp.dom().contains(owner),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
        old(krnl).allc_4k_mp.dom().contains(allc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.map().dom().contains(old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr()),
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.map().spec_index(old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr()) == thrd_ptr,
        !old(krnl).allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().map().dom().contains(old(krnl).pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().free_list_node_storage.addr()),
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1 ==> old(krnl).pcid_allc_mp.dom().contains(pcid_allc_ptr),
{
    hide(Set::is_empty);
    assert(!old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); };
    let pg_idx = page_ptr2page_index(thrd_ptr);
    let ghost uppers = krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view();
    let ghost proc_node_addr = krnl.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr();
    proof {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp);
        thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); thread_objects_wf_implies_node_slot_addrs(krnl.thrd_mp, thrd_ptr);
        thread_cpu_wf_thread_at(krnl.thrd_mp, krnl.cpu_arr, thrd_ptr); cpu_trap_frame_wf_at(krnl.cpu_trap_frame.view().view(), krnl.cpu_arr, cpu_id);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
        process_objects_wf_implies_map_perms_wf(krnl.prc_mp);
        process_objects_wf_at(krnl.prc_mp, prc_ptr);
        process_pcid_counter_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_counters_mp, prc_ptr);
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr);
        container_objects_wf_implies_map_perms_wf(krnl.ctn_mp);
        container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
        assert(krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr)) by { container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr); };
        container_process_thread_quota_sums_bounded(&*krnl, ctn_ptr, prc_ptr, thrd_ptr);
        assert(page_ptr_valid(thrd_ptr) && krnl.pg_arr.spec_index(pg_idx).view().view().state == (PageState::Allocated4k { state: Allocated4kPageState::AsThread })) by { thread_pages_wf_at(krnl.thrd_mp, krnl.pg_arr, thrd_ptr); };
        page_array_wf_at(krnl.pg_arr, pg_idx);
        assert(krnl.ctn_mp.dom().contains(owner)) by { container_owned_pages_wf_backward_at(krnl.ctn_mp, krnl.pg_arr, pg_idx); };
        kernel_inv_implies_container_allocator_4k_quota_bounded(&*krnl, owner);
        allocator_objects_wf_implies_map_perms_wf(krnl.allc_4k_mp); allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr);
        assert(!krnl.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().view().view().contains(thrd_ptr)) by { allocator_4k_free_lists_wf_cache_at(krnl.allc_4k_mp, krnl.pg_arr, allc_ptr, cpu_id, thrd_ptr); };
        assert(uppers.to_set().subset_of(krnl.ctn_mp.dom()) && !uppers.to_set().contains(ctn_ptr)) by {
            uppers.to_set_ensures(); container_uppertree_seq_wf_implies_ancestors_in_dom(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr); container_uppertree_seq_not_self(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr);
        };
        assert(krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.dom().contains(proc_node_addr)) by { krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.wf_map_at(proc_node_addr); };
        assert(krnl.cpu_arr.inv() && krnl.cpu_arr.spec_index(cpu_id).view().is_init() && krnl.cpu_arr.spec_index(cpu_id).view().view().wf()) by { cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id); };
        assert(krnl.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id) by { cpu_hw_cr3_pcid_wf_at(krnl.cpu_hw_cr3_pcid, krnl.cpu_arr, krnl.pcid_needflush, krnl.cpu_op.view().view(), cpu_id); };
        assert(krnl.pcid_needflush.inv() && krnl.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).inv()) by { pcid_needflush_wf_implies_array_inv(krnl.pcid_needflush); pcid_needflush_wf_at(krnl.pcid_needflush, cpu_id, KERNEL_DEFAULT_PCID); };
        assert(krnl.pcid_allc_mp.dom().contains(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr)) by { container_pcid_allocator_wf_container_at(krnl.ctn_mp, krnl.pcid_allc_mp, ctn_ptr); };
        assert({
            &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid
            &&& pcid_valid(pcid)
            &&& !krnl.prc_mp.spec_index(prc_ptr).view().zombie
        }) by { process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); };
    }
    let default_cr3 = krnl.dflt_pt.borrow().cr3;
    assert(page_ptr_valid(default_cr3)) by { krnl.default_pagetable_wf_implies_view_inv(); };
    let ghost old_cpu_lock_id = krnl.cpu_arr.lock_id_by_index(cpu_id);
    thread_exit_destroy_idle_cpu(krnl, Tracked(&mut *lctx), cpu_id, thrd_ptr, default_cr3, Tracked(cpu_lock_perm), Tracked(&thread_lock_perm), Tracked(needflush_lock_perm));
    proof { lctx.update_lock_id(KernelObjId::Cpu(cpu_id), old_cpu_lock_id, krnl.cpu_arr.lock_id_by_index(cpu_id)); }
    let (proc_node, quota_4k, quota_2m, quota_1g) = {
        let thread = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm));
        (thread.prc_linkedlist_node.addr(), thread.quota_4k, thread.quota_2m, thread.quota_1g)
    };
    if last {
        proof {
            pcid_free_stack_wf_at(krnl.pcid_allc_mp, krnl.pcid_counters_mp, pcid_allc_ptr, pcid);
            assert(krnl.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().wlocked_by(lctx)) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); };
        }
        let tracked lock_perm = counter_lock_perm.tracked_borrow();
        let _remaining = krnl.pcid_counters_mp.remove_holder(pcid_counters_table_ptr, pcid, Ghost(prc_ptr), Tracked(&*lctx), Tracked(lock_perm));
        if last_holder {
            let tracked lock_perm = pcid_allocator_lock_perm.tracked_borrow();
            pcid_allocator_map_release_last_holder(&mut krnl.pcid_allc_mp, Ghost(krnl.pcid_counters_mp), pcid_allc_ptr, pcid, Tracked(&*lctx), Tracked(lock_perm));
        }
    }
    let (proc_node_perm, zombie) = {
        let process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_lock_perm));
        let node_perm = process.remove_exiting_thread(proc_node, quota_4k, quota_2m, quota_1g);
        (node_perm, process.zombie)
    };
    proof {
        remove_thread_from_container_sets(&mut krnl.ctn_mp, ctn_ptr, thrd_ptr, uppers, lctx.container_lock_map(), lctx.thread_id());
        container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
        old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().index_of_first_ensures(thrd_ptr);
    }
    proof { assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned); }; }
    if zombie && root {
        let tracked container_lock_perm = container_lock_perm.tracked_borrow();
        let container = krnl.ctn_mp.borrow_mut_typed(ctn_ptr, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(container_lock_perm));
        container.zombie = true;
    }
    let tracked frame = krnl.cpu_trap_frame.borrow_mut().take(&*lctx);
    let ghost framed_k = *krnl;
    krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm)).trap_frame.put(Tracked(frame));
    proof { assert(krnl.thrd_mp.lock_id_by_key(thrd_ptr) == framed_k.thrd_mp.lock_id_by_key(thrd_ptr)) by { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }; }
    let Tracked(page_perm) = krnl.remove_thread_and_reclaim_4k_page_perm(thrd_ptr, proc_node_perm, Tracked(thread_lock_perm), Tracked(&mut *lctx));
    let ghost old_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
    let (cache_node_addr, cache_node_perm) = page_array_retire_kernel_object_4k_to_cache(&mut krnl.pg_arr, pg_idx, Tracked(page_perm), allc_ptr, cpu_id, Tracked(&*lctx), Tracked(page_lock_perm));
    proof { lctx.update_lock_id(KernelObjId::Page(pg_idx), old_page_lock_id, krnl.pg_arr.lock_id_by_index(pg_idx)); }
    krnl.allc_4k_mp.push_cache_page_typed(allc_ptr, cpu_id, cache_node_addr, cache_node_perm, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
        Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(cache_lock_perm));
    {
        let quota = krnl.allc_4k_mp.borrow_mut_quota_typed(allc_ptr, Ghost(lctx.allocator_quota_4k_lock_map()), Ghost(lctx.allocator_cache_4k_lock_map()),
            Ghost(lctx.allocator_global_pool_4k_lock_map()), Tracked(&*lctx), Tracked(quota_lock_perm));
        quota.value = quota.value + 1;
    }
    proof {
        assert(thread_exit_destroy_eof_transition_framing(*old(krnl), *krnl, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr)) by { reveal(thread_exit_destroy_eof_transition_framing); };
        assert(krnl.inv()) by {
            reveal(LockedMap::typed_lock_map_aligned);
            cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); thread_exit_destroy_eof(*old(krnl), *krnl, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr);
        };
    }
    zombie
}

/// Idle the own running cpu `cpu_id` of the exiting thread `thrd_ptr` on the default page table `default_cr3`; its extended
/// registers are reset and disabled when the thread uses them.
#[inline(always)]
fn thread_exit_destroy_idle_cpu(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, default_cr3: PageTableRoot,
    Tracked(cpu_lock_perm): Tracked<&LockPerm>, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(needflush_lock_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).cpu_arr.inv(),
        old(krnl).cpu_tlb.inv(),
        page_ptr_valid(default_cr3),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).lock_phase() is Acquire,
        old(krnl).cpu_arr.typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().wf(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        thread_cpu_wf(old(krnl).thrd_mp, old(krnl).cpu_arr),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).pcid_needflush.inv(),
        old(krnl).pcid_needflush.typed_lock_map_aligned(old(lctx).pcid_needflush_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, KERNEL_DEFAULT_PCID), TypedLockMode::Write),
        old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).inv(),
        needflush_lock_perm.state() is WriteLock,
        needflush_lock_perm.thread_id() == old(lctx).thread_id(),
        needflush_lock_perm.token() == old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread()->Write_lock_id,
        old(krnl).cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu() == cpu_id,
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).is_init(),
        old(krnl).thrd_mp.typed_lock_map_aligned(old(lctx).thread_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
    ensures
        *final(krnl) == (KernelK {
            cpu_arr: final(krnl).cpu_arr, cpu_tlb: final(krnl).cpu_tlb, pcid_needflush: final(krnl).pcid_needflush, cpu_hw_cr3_pcid: final(krnl).cpu_hw_cr3_pcid, cpu_fp: final(krnl).cpu_fp,
            ..*old(krnl)
        }),
        pcid_needflush_wf(old(krnl).pcid_needflush) ==> pcid_needflush_wf(final(krnl).pcid_needflush),
        final(krnl).pcid_needflush.inv(),
        cpu_hw_cr3_pcid_wf(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view())
            ==> cpu_hw_cr3_pcid_wf(final(krnl).cpu_hw_cr3_pcid, final(krnl).cpu_arr, final(krnl).pcid_needflush, final(krnl).cpu_op.view().view()),
        final(krnl).cpu_hw_cr3_pcid.spec_index(cpu_id as int).inv(),
        final(krnl).cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() == (default_cr3, KERNEL_DEFAULT_PCID),
        final(krnl).cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu() == old(krnl).cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu(),
        forall|c: CpuId| #![trigger final(krnl).cpu_hw_cr3_pcid.spec_index(c as int)] #![trigger old(krnl).cpu_hw_cr3_pcid.spec_index(c as int)]
            index_valid(NUM_CPUS, c) && c != cpu_id ==> final(krnl).cpu_hw_cr3_pcid.spec_index(c as int) == old(krnl).cpu_hw_cr3_pcid.spec_index(c as int),
        final(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view() == (PcidNeedFlush { needflush: false, ..old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view() }),
        final(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).is_init(),
        final(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() == old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread(),
        final(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view_ghost() == old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view_ghost(),
        final(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view_rodata() == old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view_rodata(),
        final(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).being_killed() == old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).being_killed(),
        final(krnl).pcid_needflush.typed_lock_map_aligned(final(lctx).pcid_needflush_lock_map(), final(lctx).thread_id()),
        final(krnl).pcid_needflush.entries_unchanged_except(&old(krnl).pcid_needflush, cpu_id, KERNEL_DEFAULT_PCID),
        final(krnl).cpu_tlb.inv(),
        final(krnl).cpu_tlb.view() == if old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush {
            old(krnl).cpu_tlb.view().insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { old(krnl).cpu_tlb.view() },
        forall|c: CpuId, p: Pcid| #![trigger final(krnl).cpu_tlb.spec_index((c, p))] #![trigger old(krnl).cpu_tlb.spec_index((c, p))] index_valid(NUM_CPUS, c) && pcid_valid(p)
            ==> final(krnl).cpu_tlb.spec_index((c, p)) == if old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush && c == cpu_id && p == KERNEL_DEFAULT_PCID {
                SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() }
            } else { old(krnl).cpu_tlb.spec_index((c, p)) },
        final(krnl).cpu_tlb.structure_caches() == if old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush {
            old(krnl).cpu_tlb.structure_caches().insert((cpu_id, KERNEL_DEFAULT_PCID), final(krnl).cpu_tlb.structure_cache((cpu_id, KERNEL_DEFAULT_PCID)))
        } else { old(krnl).cpu_tlb.structure_caches() },
        forall|c: CpuId, p: Pcid| #![trigger final(krnl).cpu_tlb.structure_cache((c, p))] #![trigger old(krnl).cpu_tlb.structure_cache((c, p))]
            index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != KERNEL_DEFAULT_PCID) ==> final(krnl).cpu_tlb.structure_cache((c, p)) == old(krnl).cpu_tlb.structure_cache((c, p)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        old(lctx).cpu_lock_map().index(cpu_id).lock_id == old(krnl).cpu_arr.spec_index(cpu_id).lock_id(),
        final(krnl).cpu_arr.inv(),
        final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id),
        final(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().wf(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata() == old(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view_ghost() == old(krnl).cpu_arr.spec_index(cpu_id).view().view_ghost(),
        final(krnl).cpu_arr.typed_lock_map_aligned(old(lctx).cpu_lock_map().insert(cpu_id, TypedHeldLock { lock_id: final(krnl).cpu_arr.spec_index(cpu_id).lock_id(), mode: TypedLockMode::Write }),
            final(lctx).thread_id()),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == (CpuView {
            state: CpuState::Idle, current_prc: None, current_thrd: None, current_pt: None, current_cr3: default_cr3, current_pcid: KERNEL_DEFAULT_PCID, fp_on: false,
            ..old(krnl).cpu_arr.spec_index(cpu_id).view().view().view()
        }),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm(),
        final(krnl).cpu_fp.view().view() == if old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().fp_on {
            old(krnl).cpu_fp.view().view().update(cpu_id as int, fp_init_state())
        } else { old(krnl).cpu_fp.view().view() },
{
    assert(krnl.thrd_mp.spec_index(thrd_ptr).view().uses_fp == krnl.cpu_arr.spec_index(cpu_id).view().view().view().fp_on) by { thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); };
    let uses_fp = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_lock_perm)).uses_fp;
    krnl.cpu_arr.block_current(cpu_id, default_cr3, &mut krnl.cpu_tlb, &mut krnl.pcid_needflush, &mut krnl.cpu_hw_cr3_pcid, Tracked(krnl.cpu_op.borrow()),
        Tracked(needflush_lock_perm), Tracked(&mut *lctx), Tracked(cpu_lock_perm), uses_fp, Tracked(krnl.cpu_fp.borrow_mut()));
}
} // verus!
