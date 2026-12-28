use vstd::prelude::*;
use crate::*;
use super::free_quota_4k::return_free_quota_4k;
#[cfg(verus_keep_ghost)]
use super::refund_unmap_4k_quota_eof::refund_unmap_4k_quota_owner_at_depth_implies_parent_is_previous_chain_entry;

verus! {
/// Returns `thrd_ptr`'s pending 4K quota at `depth` to `owner`'s allocator and records the quota step.
fn refund_unmap_4k_quota_level(krnl: &mut KernelK, thrd_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, depth: usize, allc_ptr: RwLockPageAllocatorPtr, amount: usize,
    Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, thread_perm: Tracked<&LockPerm>) -> (post: Ghost<KernelK>)
    requires
        old(steps).snapshot_k() == *old(krnl),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_perm.view().state() is WriteLock,
        thread_perm.view().thread_id() == old(lctx).thread_id(),
        thread_perm.view().token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(owner),
        old(krnl).ctn_mp.spec_index(owner).view_rodata().view().depth == depth,
        old(krnl).ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        depth <= old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth,
        if depth == old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth { owner == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn }
        else { old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth as int) == owner },
        depth > 0 ==> old(krnl).ctn_mp.dom().contains(old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth - 1))
            && old(krnl).ctn_mp.spec_index(old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth - 1)).view_rodata().view().depth == depth - 1,
        0 < amount,
        amount == old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_4k_at_depth(depth),
    ensures
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view().push(final(steps).view().last()),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view().last().old_u == kernel_k_to_kernel_u(*old(krnl)),
        kernel_u_container_quota_4k_increased(final(steps).view().last().old_u, final(steps).view().last().new_u, old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
        final(steps).view().last().new_u == kernel_k_to_kernel_u(post.view()),
        kernel_container_quota_4k_changed(old(krnl), &post.view(), owner, amount as int),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
            ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), p) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), p),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        held_iommu_tables_unchanged(old(krnl).it_mp, final(krnl).it_mp, old(lctx)),
        held_pages_unchanged(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
            indirect_free_quota_pending_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_4k_at_depth(depth) == 0,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view() == if depth == old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth { 0usize } else { old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view() },
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view() == if depth < old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth { old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().update(depth as int, 0usize) }
            else { old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view() },
        final(krnl).ctn_mp.dom().contains(owner),
        depth > 0 ==> final(krnl).ctn_mp.dom().contains(old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth - 1))
            && final(krnl).ctn_mp.spec_index(old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth - 1)).view_rodata().view().depth == depth - 1,
{
    let ghost mut post = *krnl;
    let mut counter = amount;
    assert(krnl.allc_4k_mp.dom().contains(allc_ptr) && krnl.allc_4k_mp.spec_index(allc_ptr).wf()) by { container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, owner); allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr); };
    proof {
        let origin = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
        assert(steps.snapshot_k().ctn_mp.dom().contains(origin) && (owner == origin || steps.snapshot_k().ctn_mp.spec_index(origin).view().uppertree_seq.view().contains(owner))) by {
            container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); container_thread_wf_owned_thread_at(krnl.ctn_mp, krnl.thrd_mp, origin, thrd_ptr); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
            broadcast use vstd::seq::Seq::lemma_index_contains;
        };
    }
    let Tracked(quota_perm) = krnl.wlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx));
    return_free_quota_4k(krnl, thrd_ptr, owner, depth, allc_ptr, &mut counter, Tracked(&mut *lctx), thread_perm, Tracked(&quota_perm));
    proof { held_threads_unchanged_except_for_unchanged_except(old(krnl).thrd_mp, krnl.thrd_mp, old(lctx), thrd_ptr); }
    assert(krnl.allc_4k_mp.spec_index(allc_ptr).wf()) by { allocator_objects_wf_at(krnl.allc_4k_mp, allc_ptr); };
    krnl.wunlock_allocator_quota_4k(allc_ptr, Tracked(&mut *lctx), Tracked(quota_perm));
    proof {
        assert(typed_lock_maps_unchanged(old(lctx), lctx)) by { broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged; };
        assert(kernel_container_quota_4k_changed(&steps.snapshot_k(), &*krnl, owner, amount as int)) by {
            reveal(kernel_container_quota_4k_changed); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
        };
        post = *krnl;
        krnl.kernel_step_boundary_container_quota_4k_changed(&mut *lctx, &mut *steps, owner, amount as int, old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
        assert(krnl.ctn_mp.dom().contains(owner) && (depth > 0 ==> krnl.ctn_mp.dom().contains(old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth - 1))
            && krnl.ctn_mp.spec_index(old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth - 1)).view_rodata().view().depth == depth - 1)) by {
            let origin = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
            let uppers = krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view();
            thread_objects_wf_at(krnl.thrd_mp, thrd_ptr); container_uppertree_seq_wf_at(krnl.rt_ctn, krnl.ctn_mp, origin, owner); container_uppertree_seq_wf_at(krnl.rt_ctn, krnl.ctn_mp, origin, uppers[depth - 1]);
            broadcast use vstd::seq::Seq::lemma_index_contains;
        };
    }
    Ghost(post)
}

/// Refunds `thrd_ptr`'s pending 4K quota at `depth` to `owner`, clears that pending counter, and returns `owner`'s parent (or `owner` at depth 0).
fn refund_unmap_4k_quota_at_depth(krnl: &mut KernelK, thrd_ptr: RwLockThreadPtr, owner: RwLockContainerPtr, depth: usize, thread_depth: usize, indirect: &mut [usize; MAX_CONTAINER_TREE_DEPTH], direct: &mut usize,
    Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, thread_perm: Tracked<&LockPerm>) -> (ret: (RwLockContainerPtr, Ghost<KernelK>))
    requires
        old(steps).snapshot_k() == *old(krnl),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_perm.view().state() is WriteLock,
        thread_perm.view().thread_id() == old(lctx).thread_id(),
        thread_perm.view().token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        thread_depth == old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().len() == thread_depth,
        depth <= thread_depth <= MAX_CONTAINER_TREE_DEPTH,
        *old(direct) == old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
        forall|d: int| #![trigger old(indirect)[d]] #![trigger old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d)] 0 <= d < old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth
            ==> old(indirect)[d] == old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d),
        depth < thread_depth ==> *old(direct) == 0,
        forall|d: int| #![trigger old(indirect)[d]] depth < d < thread_depth ==> old(indirect)[d] == 0,
        old(krnl).ctn_mp.dom().contains(owner),
        old(krnl).ctn_mp.spec_index(owner).view_rodata().view().depth == depth,
        old(krnl).ctn_mp.spec_index(old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn).view_rodata().view().depth == thread_depth,
        if depth == thread_depth { owner == old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn } else { old(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth as int) == owner },
    ensures
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + 1,
        final(steps).view().len() == old(steps).view().len() ==> final(steps).view() == old(steps).view(),
        depth == thread_depth && *old(direct) == 0 ==> final(steps).view().len() == old(steps).view().len(),
        final(steps).view().len() == old(steps).view().len() + 1 ==> {
            let own = old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
            let q_pre = old(krnl).allc_4k_mp.spec_index(old(krnl).ctn_mp.spec_index(own).view_rodata().view().allc_ptr_4k).quota.view().view();
            let q_post = ret.1.view().allc_4k_mp.spec_index(ret.1.view().ctn_mp.spec_index(own).view_rodata().view().allc_ptr_4k).quota.view().view();
            &&& final(steps).view() == old(steps).view().push(final(steps).view().last())
            &&& final(steps).view().last().old_u == kernel_k_to_kernel_u(*old(krnl))
            &&& kernel_u_container_quota_4k_increased(final(steps).view().last().old_u, final(steps).view().last().new_u, own)
            &&& final(steps).view().last().new_u == kernel_k_to_kernel_u(ret.1.view())
            &&& ret.1.view() == (KernelK { cpu_op: ret.1.view().cpu_op, thrd_mp: ret.1.view().thrd_mp, allc_4k_mp: ret.1.view().allc_4k_mp, ..*old(krnl) })
            &&& q_post != q_pre ==> depth == thread_depth && 0 < *old(direct) && q_post == q_pre + *old(direct)
        },
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        forall|held_cpu_id: CpuId| #![trigger final(lctx).cpu_lock_map().dom().contains(held_cpu_id)] final(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(final(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_page: PageIndex| #![trigger final(lctx).page_lock_map().dom().contains(held_page)] final(lctx).page_lock_map().dom().contains(held_page) ==> final(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
            ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), p) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), p),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        held_iommu_tables_unchanged(old(krnl).it_mp, final(krnl).it_mp, old(lctx)),
        held_pages_unchanged(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
            indirect_free_quota_pending_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().len() == thread_depth,
        *final(direct) == 0,
        *final(direct) == final(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
        forall|d: int| #![trigger final(indirect)[d]] #![trigger final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d)] 0 <= d < final(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth
            ==> final(indirect)[d] == final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d),
        forall|d: int| #![trigger final(indirect)[d]] depth <= d < thread_depth ==> final(indirect)[d] == 0,
        final(krnl).ctn_mp.dom().contains(ret.0),
        depth > 0 ==> final(krnl).ctn_mp.spec_index(ret.0).view_rodata().view().depth == depth - 1,
        depth > 0 ==> final(krnl).thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth as int - 1) == ret.0,
{
    let ghost mut post = *krnl;
    assert(krnl.ctn_mp.view().spec_index(owner).is_init() && krnl.ctn_mp.view().spec_index(owner).addr() == owner) by { container_objects_wf_at(krnl.ctn_mp, owner); };
    let ro = krnl.ctn_mp.borrow_rodata(owner).borrow();
    let parent = ro.parent;
    let allc_ptr = ro.allc_ptr_4k;
    assert(depth > 0 ==> parent is Some && krnl.ctn_mp.dom().contains(parent.unwrap()) && krnl.ctn_mp.spec_index(parent.unwrap()).view_rodata().view().depth == depth - 1
        && krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(depth as int - 1) == parent.unwrap()) by {
        if depth > 0 { refund_unmap_4k_quota_owner_at_depth_implies_parent_is_previous_chain_entry(*krnl, thrd_ptr, owner, depth); }
    };
    let counter = if depth == thread_depth { *direct } else { indirect[depth] };
    if counter != 0 {
        let Ghost(p) = refund_unmap_4k_quota_level(krnl, thrd_ptr, owner, depth, allc_ptr, counter, Tracked(&mut *lctx), Tracked(&mut *steps), thread_perm);
        proof {
            post = p;
            let own = old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
            reveal(kernel_container_quota_4k_changed); container_thread_wf_thread_at(old(krnl).ctn_mp, old(krnl).thrd_mp, thrd_ptr);
        }
    } else {
        proof { held_kernel_objects_unchanged_reflexive(krnl, lctx); }
    }
    if depth == thread_depth { *direct = 0; } else { indirect[depth] = 0; }
    if depth > 0 { (parent.unwrap(), Ghost(post)) } else { (owner, Ghost(post)) }
}

pub fn refund_unmap_4k_quota(krnl: &mut KernelK, thrd_ptr: RwLockThreadPtr, indirect: &mut [usize; MAX_CONTAINER_TREE_DEPTH], direct: &mut usize,
    Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, thread_perm: Tracked<&LockPerm>) -> (ret: Ghost<(Seq<KernelK>, Seq<KernelK>)>)
    requires
        old(steps).snapshot_k() == *old(krnl),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
        forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_perm.view().state() is WriteLock,
        thread_perm.view().thread_id() == old(lctx).thread_id(),
        thread_perm.view().token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        *old(direct) == old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
        forall|d: int| #![trigger old(indirect)[d]] 0 <= d < old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth ==> old(indirect)[d] == old(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d),
        index_valid(NUM_CPUS, old(lctx).cpu_id()),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), old(lctx).cpu_id(), TypedLockMode::Write),
        old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc, TypedLockMode::Write) || !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
    ensures
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len() <= old(steps).view().len() + MAX_CONTAINER_TREE_DEPTH + 1,
        *old(direct) == 0 ==> final(steps).view().len() <= old(steps).view().len() + MAX_CONTAINER_TREE_DEPTH,
        forall|j: int| #![trigger final(steps).view()[j]] 0 <= j < old(steps).view().len() ==> final(steps).view()[j] == old(steps).view()[j],
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view().len() == old(steps).view().len() + ret.view().0.len(),
        ret.view().1.len() == ret.view().0.len(),
        forall|k: int| #![trigger ret.view().0[k]] 0 <= k < ret.view().0.len() ==> {
            let own = old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
            let step = final(steps).view()[old(steps).view().len() + k];
            let q_pre = ret.view().0[k].allc_4k_mp.spec_index(ret.view().0[k].ctn_mp.spec_index(own).view_rodata().view().allc_ptr_4k).quota.view().view();
            let q_post = ret.view().1[k].allc_4k_mp.spec_index(ret.view().1[k].ctn_mp.spec_index(own).view_rodata().view().allc_ptr_4k).quota.view().view();
            &&& step.old_u == kernel_k_to_kernel_u(ret.view().0[k])
            &&& kernel_u_container_quota_4k_increased(step.old_u, step.new_u, own)
            &&& step.new_u == kernel_k_to_kernel_u(ret.view().1[k])
            &&& ret.view().1[k] == (KernelK { cpu_op: ret.view().1[k].cpu_op, thrd_mp: ret.view().1[k].thrd_mp, allc_4k_mp: ret.view().1[k].allc_4k_mp, ..ret.view().0[k] })
            &&& q_post != q_pre ==> 0 < *old(direct) && q_post == q_pre + *old(direct)
            &&& ret.view().0[k].inv()
            &&& typed_lock_maps_aligned(&ret.view().0[k], old(lctx))
            &&& ret.view().0[k].thrd_mp.dom().contains(thrd_ptr)
            &&& ret.view().0[k].thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: ret.view().0[k].thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
                indirect_free_quota_pending_4k: ret.view().0[k].thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() })
            &&& held_processes_unchanged(old(krnl).prc_mp, ret.view().0[k].prc_mp, old(lctx))
            &&& held_threads_unchanged_except(old(krnl).thrd_mp, ret.view().0[k].thrd_mp, old(lctx), set![thrd_ptr])
            &&& held_cpus_unchanged(old(krnl).cpu_arr, ret.view().0[k].cpu_arr, old(lctx))
            &&& ret.view().0[k].cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int]
        },
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        held_containers_unchanged(old(krnl).ctn_mp, final(krnl).ctn_mp, old(lctx)),
        held_processes_unchanged(old(krnl).prc_mp, final(krnl).prc_mp, old(lctx)),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
            ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), p) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), p),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        held_iommu_tables_unchanged(old(krnl).it_mp, final(krnl).it_mp, old(lctx)),
        held_pages_unchanged(old(krnl).pg_arr, final(krnl).pg_arr, old(lctx)),
        held_cpus_unchanged(old(krnl).cpu_arr, final(krnl).cpu_arr, old(lctx)),
        held_threads_unchanged_except(old(krnl).thrd_mp, final(krnl).thrd_mp, old(lctx), set![thrd_ptr]),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
            indirect_free_quota_pending_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        *final(direct) == 0,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view() == 0,
        forall|d: int| #![trigger final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d)] 0 <= d < final(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth
            ==> final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d) == 0,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().len() == old(krnl).thrd_mp.spec_index(thrd_ptr).view().ctn_depth,
{
    hide(Set::is_empty);
    assert(krnl.thrd_mp.perms_wf() && krnl.thrd_mp.spec_index(thrd_ptr).inv() && krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().len() == krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth) by {
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, thrd_ptr);
    };
    let thread = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), thread_perm);
    let thread_depth = thread.ctn_depth;
    let mut owner = thread.owning_ctn;
    assert(held_containers_unchanged(krnl.ctn_mp, krnl.ctn_mp, lctx) && held_processes_unchanged(krnl.prc_mp, krnl.prc_mp, lctx) && held_pagetables_unchanged(krnl.pt_mp, krnl.pt_mp, lctx)
        && held_iommu_tables_unchanged(krnl.it_mp, krnl.it_mp, lctx) && held_pages_unchanged(krnl.pg_arr, krnl.pg_arr, lctx) && held_cpus_unchanged(krnl.cpu_arr, krnl.cpu_arr, lctx)) by { held_kernel_objects_unchanged_reflexive(krnl, lctx); };
    assert(krnl.ctn_mp.dom().contains(owner) && krnl.ctn_mp.spec_index(owner).view_rodata().view().depth == thread_depth && thread_depth <= MAX_CONTAINER_TREE_DEPTH) by {
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); container_objects_wf_at(krnl.ctn_mp, owner);
    };
    proof { held_threads_unchanged_except_for_unchanged_except(krnl.thrd_mp, krnl.thrd_mp, lctx, thrd_ptr); }
    let ghost mut refunds: Seq<KernelK> = Seq::empty();
    let ghost mut posts: Seq<KernelK> = Seq::empty();
    let mut remaining = thread_depth + 1;
    while remaining > 0
        invariant
            steps.snapshot_k() == *krnl,
            old(steps).view().len() <= steps.view().len() <= old(steps).view().len() + thread_depth + 1 - remaining,
            remaining == thread_depth + 1 ==> *direct == *old(direct),
            *old(direct) == 0 && remaining <= thread_depth ==> steps.view().len() + remaining <= old(steps).view().len() + thread_depth,
            forall|j: int| #![trigger steps.view()[j]] 0 <= j < old(steps).view().len() ==> steps.view()[j] == old(steps).view()[j],
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, steps.view()),
            steps.view().len() == old(steps).view().len() + refunds.len(),
            posts.len() == refunds.len(),
            forall|k: int| #![trigger refunds[k]] 0 <= k < refunds.len() ==> {
                let own = old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
                let step = steps.view()[old(steps).view().len() + k];
                let q_pre = refunds[k].allc_4k_mp.spec_index(refunds[k].ctn_mp.spec_index(own).view_rodata().view().allc_ptr_4k).quota.view().view();
                let q_post = posts[k].allc_4k_mp.spec_index(posts[k].ctn_mp.spec_index(own).view_rodata().view().allc_ptr_4k).quota.view().view();
                &&& step.old_u == kernel_k_to_kernel_u(refunds[k])
                &&& kernel_u_container_quota_4k_increased(step.old_u, step.new_u, own)
                &&& step.new_u == kernel_k_to_kernel_u(posts[k])
                &&& posts[k] == (KernelK { cpu_op: posts[k].cpu_op, thrd_mp: posts[k].thrd_mp, allc_4k_mp: posts[k].allc_4k_mp, ..refunds[k] })
                &&& q_post != q_pre ==> 0 < *old(direct) && q_post == q_pre + *old(direct)
                &&& refunds[k].inv()
                &&& typed_lock_maps_aligned(&refunds[k], old(lctx))
                &&& refunds[k].thrd_mp.dom().contains(thrd_ptr)
                &&& refunds[k].thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: refunds[k].thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
                    indirect_free_quota_pending_4k: refunds[k].thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() })
                &&& held_processes_unchanged(old(krnl).prc_mp, refunds[k].prc_mp, old(lctx))
                &&& held_threads_unchanged_except(old(krnl).thrd_mp, refunds[k].thrd_mp, old(lctx), set![thrd_ptr])
                &&& held_cpus_unchanged(old(krnl).cpu_arr, refunds[k].cpu_arr, old(lctx))
                &&& refunds[k].cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int]
            },
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> krnl.cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
            index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> krnl.cpu_op.view().view()[old(lctx).cpu_id() as int] == old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int],
            krnl.inv(),
            typed_lock_maps_aligned(krnl, lctx),
            lctx.lock_phase() is Acquire,
            krnl.thrd_mp.dom().contains(thrd_ptr),
            typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            thread_perm.view().state() is WriteLock,
            thread_perm.view().thread_id() == lctx.thread_id(),
            thread_perm.view().token() == krnl.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            *direct == krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
            forall|d: int| #![trigger indirect[d]] #![trigger krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d)] 0 <= d < krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth
                ==> indirect[d] == krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().spec_index(d),
            typed_lock_maps_unchanged(old(lctx), lctx),
            lctx.pcid_needflush_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.cpu_offline_flag_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger lctx.cpu_lock_map().dom().contains(held_cpu_id)] lctx.cpu_lock_map().dom().contains(held_cpu_id) ==> !(krnl.cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger lctx.page_lock_map().dom().contains(held_page)] lctx.page_lock_map().dom().contains(held_page) ==> krnl.pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
            lctx.allocator_quota_4k_lock_map().dom().is_empty(),
            lctx.allocator_quota_2m_lock_map().dom().is_empty(),
            lctx.allocator_quota_1g_lock_map().dom().is_empty(),
            lctx.cpu_id() == old(lctx).cpu_id(),
            lctx.thread_id() == old(lctx).thread_id(),
            remaining <= thread_depth + 1,
            thread_depth <= MAX_CONTAINER_TREE_DEPTH,
            thread_depth == krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth,
            krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k.view().len() == thread_depth,
            krnl.ctn_mp.dom().contains(owner),
            remaining > 0 ==> krnl.ctn_mp.spec_index(owner).view_rodata().view().depth == remaining - 1,
            remaining > 0 ==> (if remaining == thread_depth + 1 { owner == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn } else { krnl.thrd_mp.spec_index(thrd_ptr).view().upper_ctn_seq.view().spec_index(remaining as int - 1) == owner }),
            remaining <= thread_depth ==> *direct == 0,
            forall|d: int| #![trigger indirect[d]] remaining <= d < thread_depth ==> indirect[d] == 0,
            held_containers_unchanged(old(krnl).ctn_mp, krnl.ctn_mp, old(lctx)),
            held_processes_unchanged(old(krnl).prc_mp, krnl.prc_mp, old(lctx)),
            held_pagetables_unchanged(old(krnl).pt_mp, krnl.pt_mp, old(lctx)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), p),
            held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), krnl.pt_mp, krnl.pt_lower.view(), old(lctx)),
            held_iommu_tables_unchanged(old(krnl).it_mp, krnl.it_mp, old(lctx)),
            held_pages_unchanged(old(krnl).pg_arr, krnl.pg_arr, old(lctx)),
            held_cpus_unchanged(old(krnl).cpu_arr, krnl.cpu_arr, old(lctx)),
            held_threads_unchanged_except(old(krnl).thrd_mp, krnl.thrd_mp, old(lctx), set![thrd_ptr]),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
                indirect_free_quota_pending_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
            krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            krnl.thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            index_valid(NUM_CPUS, old(lctx).cpu_id()),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), old(lctx).cpu_id(), TypedLockMode::Write),
            old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
            typed_lock_map_contains_mode(old(lctx).process_lock_map(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc, TypedLockMode::Write) || !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
            old(krnl).inv(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
        decreases remaining,
    {
        let depth = remaining - 1;
        let ghost (krnl_i, len_i) = (*krnl, steps.view().len());
        assert(krnl.ctn_mp.spec_index(krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn).view_rodata().view().depth == thread_depth) by { container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); };
        let (next_owner, post) = refund_unmap_4k_quota_at_depth(krnl, thrd_ptr, owner, depth, thread_depth, indirect, direct, Tracked(&mut *lctx), Tracked(&mut *steps), thread_perm);
        owner = next_owner;
        proof { if steps.view().len() > len_i { refunds = refunds.push(krnl_i); posts = posts.push(post.view()); } }
        remaining = depth;
    }
    Ghost((refunds, posts))
}
}
