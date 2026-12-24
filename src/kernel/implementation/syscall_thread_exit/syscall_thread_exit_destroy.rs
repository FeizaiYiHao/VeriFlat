use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_destroy_eof::thread_exit_destroy_eof_fields;
use super::syscall_thread_exit_destroy_helpers::thread_exit_destroy_remove_thread;

verus! {
/// Remove the running exiting thread and release every lock of the exit step, the container's only for its root process (`root`):
/// `cpu_id` goes idle on the default page table, the process drops the thread and absorbs its quotas, a zombie root process makes the
/// container a zombie, the containers drop the thread, and the thread's page returns to shard `cpu_id` of the 4K allocator of its owner
/// `owner`, whose quota grows by one; a zombie releases its PCID to the write-held PCID allocator `pcid_allc_ptr`
/// of the container. `start` is the state at the start of the step, before the PCID allocator, page, allocator, and
/// needflush locks were taken. For the root process the step ends once the process is released, at the returned state, with the
/// cpu and the container still write-held, and a section of its own releases the container first, then the cpu, as the
/// container release step; any other exit records no step here.
pub(super) fn thread_exit_destroy(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Ghost(start): Ghost<KernelK>, cpu_id: CpuId,
    ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr,
    pcid_counters_table_ptr: RwLockPcidCountersPtr, pcid: Pcid, last: bool, last_holder: bool,
    Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(container_lock_perm): Tracked<Option<LockPerm>>, Tracked(process_lock_perm): Tracked<LockPerm>,
    Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(page_lock_perm): Tracked<LockPerm>, Tracked(cache_lock_perm): Tracked<LockPerm>,
    Tracked(quota_lock_perm): Tracked<LockPerm>, Tracked(needflush_lock_perm): Tracked<LockPerm>, Tracked(counter_lock_perm): Tracked<Option<LockPerm>>,
    Tracked(pcid_allocator_lock_perm): Tracked<Option<LockPerm>>, root: bool,
) -> (exited: Ghost<KernelK>)
    requires
        old(steps).snapshot_k() == start,
        root ==> old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        root ==> old(krnl).ctn_mp.spec_index(ctn_ptr).control() is WriteOwner,
        ({
            let p = old(krnl).prc_mp.spec_index(prc_ptr).view().pcid;
            let owner = old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn;
            let table = pcid_counters_ptr(old(krnl).ctn_mp.spec_index(owner).view_rodata().view().pcid_allc_ptr);
            old(krnl).pcid_counters_mp.spec_index(table).cells.spec_index(p).view().view().count == start.pcid_counters_mp.spec_index(table).cells.spec_index(p).view().view().count
        }),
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
        *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, allc_4k_mp: old(krnl).allc_4k_mp, pcid_needflush: old(krnl).pcid_needflush, pcid_allc_mp: old(krnl).pcid_allc_mp, pcid_counters_mp: old(krnl).pcid_counters_mp, ..start }),
        forall|c: CpuId, p: Pcid| #![trigger old(krnl).pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p)
            ==> old(krnl).pcid_needflush.spec_index(c, p).view() == start.pcid_needflush.spec_index(c, p).view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&start, &KernelK { pcid_allc_mp: start.pcid_allc_mp, ..*old(krnl) }),
        if old(krnl).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() == 1 {
            &&& old(krnl).pcid_allc_mp.unchanged_except(&start.pcid_allc_mp, pcid_allc_ptr)
            &&& old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).view() == start.pcid_allc_mp.spec_index(pcid_allc_ptr).view()
        } else { old(krnl).pcid_allc_mp == start.pcid_allc_mp },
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
        final(lctx).no_locks_held(),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        !root ==> {
            &&& *final(steps) == *old(steps)
            &&& kernel_thread_exit_fields(&start, final(krnl), cpu_id, thrd_ptr, old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush, false)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is None
            &&& forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)] start.ctn_mp.dom().contains(c) ==> {
                &&& final(krnl).ctn_mp.spec_index(c).locking_thread() == start.ctn_mp.spec_index(c).locking_thread()
                &&& final(krnl).ctn_mp.spec_index(c).write_owner_u() == start.ctn_mp.spec_index(c).write_owner_u()
            }
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() is None
        },
        root ==> {
            let e = exited@;
            let release = final(steps).view().last();
            &&& e.inv()
            &&& kernel_thread_exit_fields(&start, &e, cpu_id, thrd_ptr, old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush, true)
            &&& e.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)
            &&& forall|c: RwLockContainerPtr| #![trigger e.ctn_mp.spec_index(c)] start.ctn_mp.dom().contains(c) ==> {
                &&& e.ctn_mp.spec_index(c).locking_thread() == start.ctn_mp.spec_index(c).locking_thread()
                &&& e.ctn_mp.spec_index(c).write_owner_u() == start.ctn_mp.spec_index(c).write_owner_u()
            }
            &&& e.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id)
            &&& e.ctn_mp.spec_index(ctn_ptr).write_owner_u() is Some
            &&& e.prc_mp.spec_index(prc_ptr).locking_thread() is None
            &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(start), new_u: kernel_k_to_kernel_u(e) }).push(release)
            &&& release.new_u == kernel_k_to_kernel_u(*final(krnl))
            &&& container_release_step_pre(release.old_u, cpu_id)
            &&& container_release_step(release.old_u, kernel_k_to_kernel_u(*final(krnl)), cpu_id)
            &&& final(steps).snapshot_k() == *final(krnl)
        },
{
    assert(!old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); };
    let pg_idx = page_ptr2page_index(thrd_ptr);
    let ghost proc_node_addr = krnl.thrd_mp.spec_index(thrd_ptr).view().prc_linkedlist_node.addr();
    let ghost cache_node_addr = krnl.pg_arr.spec_index(pg_idx).view().view().free_list_node_storage.addr();
    let zombie = thread_exit_destroy_remove_thread(krnl, Tracked(&mut *lctx), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, pcid_allc_ptr, pcid_counters_table_ptr, pcid, last, last_holder,
        Tracked(&cpu_lock_perm), Tracked(&container_lock_perm), Tracked(&process_lock_perm), Tracked(thread_lock_perm), Tracked(&page_lock_perm), Tracked(&cache_lock_perm),
        Tracked(&quota_lock_perm), Tracked(&needflush_lock_perm), Tracked(&counter_lock_perm), Tracked(&pcid_allocator_lock_perm), root);
    let ghost mid = *krnl;
    if last_holder {
        let tracked pcid_allocator_lock_perm = pcid_allocator_lock_perm.tracked_unwrap();
        krnl.wunlock_pcid_allocator(pcid_allc_ptr, Tracked(&mut *lctx), Tracked(pcid_allocator_lock_perm));
    }
    if zombie {
        let tracked counter_lock_perm = counter_lock_perm.tracked_unwrap();
        krnl.wunlock_pcid_counter(pcid_counters_table_ptr, pcid, Tracked(&mut *lctx), Tracked(counter_lock_perm));
    }
    let ghost unlocked_k = *krnl;
    krnl.wunlock_pcid_needflush(cpu_id, KERNEL_DEFAULT_PCID, Tracked(&mut *lctx), Tracked(needflush_lock_perm));
    krnl.wunlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx), Tracked(quota_lock_perm));
    krnl.wunlock_allocator_cache_4k(allc_ptr, cpu_id, Tracked(&mut *lctx), Tracked(cache_lock_perm));
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
    krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
    let ghost exited = *krnl;
    proof {
        if root {
            // the exit step ends here, with the cpu and the container still held
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&unlocked_k, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &KernelK { pcid_allc_mp: mid.pcid_allc_mp, ..*krnl })) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            container_pcid_allocator_wf_container_at(old(krnl).ctn_mp, old(krnl).pcid_allc_mp, ctn_ptr);
            assert(mid.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(mid.cpu_op.view().view(), mid.cpu_arr, cpu_id); };
            assert(krnl.cpu_op.view().view() =~= mid.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep));
            thread_exit_destroy_eof_fields(start, *old(krnl), mid, *krnl, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr, true);
            let exit_lctx = *lctx;
            assert(krnl.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn == ctn_ptr) by { reveal(kernel_thread_exit_fields); };
            assert(krnl.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)) by { reveal(LockedArray::typed_lock_map_aligned); };
            krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
            assert(kernel_k_to_kernel_u(steps.snapshot_k()) != kernel_k_to_kernel_u(*krnl)) by {
                reveal(kernel_thread_exit_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&start); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&*krnl);
            };
            krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
            // the release section: the container first, then the cpu
            kernel_step_boundary_framing_implies_held_lock_ids_unchanged(exited, *krnl, exit_lctx);
            assert(exit_lctx.cpu_lock_map().dom().contains(cpu_id) && exit_lctx.container_lock_map().dom().contains(ctn_ptr));
            assert(krnl.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)) by { reveal(LockedArray::typed_lock_map_aligned); };
            krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
            container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
            container_process_wf_root_at(krnl.ctn_mp, krnl.prc_mp, ctn_ptr);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.ctn_mp.spec_index(ctn_ptr).view().root_prc);
        }
    }
    let ghost release_k = *krnl;
    if root {
        let tracked container_lock_perm = container_lock_perm.tracked_unwrap();
        krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
    }
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof {
        if root {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&release_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&release_k, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
        } else {
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&unlocked_k, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &KernelK { pcid_allc_mp: mid.pcid_allc_mp, ..*krnl })) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            container_pcid_allocator_wf_container_at(old(krnl).ctn_mp, old(krnl).pcid_allc_mp, ctn_ptr);
            thread_exit_destroy_eof_fields(start, *old(krnl), mid, *krnl, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, owner, allc_ptr, root, proc_node_addr, cache_node_addr, false);
        }
    }
    Ghost(exited)
}
} // verus!
