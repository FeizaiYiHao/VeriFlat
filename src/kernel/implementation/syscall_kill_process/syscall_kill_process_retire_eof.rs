use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_retire_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_retire_eof_memory::kill_retire_eof_memory;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_retire_eof_process::{kill_retire_eof_container_relations, kill_retire_eof_iommu, kill_retire_eof_process_relations, kill_retire_eof_tlb};
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_retire_eof_tree::kill_retire_eof_tree;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_retire_pages::kernel_inv_implies_kill_retire_pages_held_allocated_4k_and_uncached;

verus! {
/// The retired zombie, its tables, and its pages returned to its container's 4K allocator keep the kernel invariant.
pub(crate) proof fn kill_retire_eof(
    pre: KernelK, post: KernelK, lctx: LocalContext, cpu_id: CpuId, target: RwLockProcessPtr, parent_ptr: RwLockProcessPtr,
    ctn_ptr: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        pre.inv(),
        kill_retire_eof_transition_framing(pre, post, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr),
        index_valid(NUM_CPUS, cpu_id),
        pre.prc_mp.dom().contains(target),
        pre.prc_mp.spec_index(target).locking_thread() is Write,
        pre.prc_mp.spec_index(target).being_killed(),
        pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().children.view().len() == 0,
        pre.prc_mp.spec_index(target).view().owned_threads.view().len() == 0,
        pre.prc_mp.spec_index(target).view_rodata().view().parent == Some(parent_ptr),
        pre.prc_mp.spec_index(target).view_rodata().view().owning_container == ctn_ptr,
        pre.prc_mp.dom().contains(parent_ptr),
        parent_ptr != target,
        pre.prc_mp.spec_index(target).view().uppertree_seq.view().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view().children.map().dom().contains(pre.prc_mp.spec_index(target).view().parent_linkedlist_node.addr()),
        pre.prc_mp.spec_index(parent_ptr).view().children.map().spec_index(pre.prc_mp.spec_index(target).view().parent_linkedlist_node.addr()) == target,
        pre.pt_mp.dom().contains(pre.prc_mp.spec_index(target).view().pagetable),
        pre.pt_mp.spec_index(pre.prc_mp.spec_index(target).view().pagetable).wlocked_by_thread(lctx.thread_id()),
        kill_retire_tables_emptied(pre, target),
        pre.prc_mp.spec_index(target).view().iommu_table is Some ==> pre.it_mp.dom().contains(pre.prc_mp.spec_index(target).view().iommu_table->Some_0) && pre.it_mp.spec_index(pre.prc_mp.spec_index(target).view().iommu_table->Some_0).wlocked_by_thread(lctx.thread_id()),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allocator_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        kill_retire_pages(pre, target).no_duplicates(),
        page_array_wf(post.pg_arr),
        container_perms_wf(post.ctn_mp),
        process_perms_wf(post.prc_mp),
        pagetable_perms_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
        iommu_table_perms_wf(post.it_mp),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
        pre.prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.process_lock_map(), target, TypedLockMode::Write),
        forall|d: RwLockProcessPtr| #![trigger lctx.process_lock_map().dom().contains(d)] lctx.process_lock_map().dom().contains(d) && pre.prc_mp.spec_index(d).killer_info() is Some
            ==> pre.prc_mp.spec_index(d).killer_info()->Some_0.process != target && pre.prc_mp.spec_index(d).view_rodata().view().owning_container == ctn_ptr,
        pre.ctn_mp.typed_lock_map_aligned(lctx.container_lock_map(), lctx.thread_id()),
        forall|c: RwLockContainerPtr| #![trigger lctx.container_lock_map().dom().contains(c)] lctx.container_lock_map().dom().contains(c) && pre.ctn_mp.spec_index(c).killer_info() is Some
            ==> pre.ctn_mp.spec_index(c).killer_info()->Some_0.process != target,
        forall|u: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(u).locking_thread()]
            pre.thrd_mp.dom().contains(u) && pre.thrd_mp.spec_index(u).wlocked_by_thread(lctx.thread_id()) ==> !pre.thrd_mp.spec_index(u).being_killed(),
    ensures
        post.inv(),
        !post.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes.view().is_empty(),
        crate::kernel::step_boundary_holdings::table_roots_kept(pre, post, lctx.thread_id()),
{
    kernel_inv_implies_kill_retire_pages_held_allocated_4k_and_uncached(pre, target, kill_retire_pages(pre, target).to_set(), allc_ptr, cpu_id);
    kill_retire_eof_memory(pre, post, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_container_relations(pre, post, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_process_relations(pre, post, lctx, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_iommu(pre, post, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_tlb(pre, post, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_tree(pre, post, cpu_id, target, parent_ptr, ctn_ptr, allc_ptr);
    assert(crate::kernel::step_boundary_holdings::table_roots_kept(pre, post, lctx.thread_id())) by {
        reveal(kill_retire_eof_transition_framing);
        reveal(iommu_table_tlb_entries_present);
    };
}

/// Close the nonroot retirement after returning the allocator quota, cache, and page lock permits.
pub(crate) proof fn kill_retire_commit_eof_implies_other_threads_holdings_kept(
    entry: KernelK, mid: KernelK, post: KernelK, actor: LockThreadId, cpu_id: CpuId,
    target: RwLockProcessPtr, parent_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        entry.inv(),
        index_valid(NUM_CPUS, cpu_id),
        entry.allc_4k_mp.dom().contains(allc_ptr),
        entry.prc_mp.dom().contains(target),
        entry.pt_mp.dom().contains(entry.prc_mp.spec_index(target).view().pagetable),
        entry.pt_mp.spec_index(entry.prc_mp.spec_index(target).view().pagetable).wlocked_by_thread(actor),
        ({
            let pt = whole_pagetable(entry.pt_mp, entry.pt_lower.view(), entry.prc_mp.spec_index(target).view().pagetable);
            forall|l4i: L4Index| #![trigger pt.spec_resolve_mapping_l4(l4i)]
                pt.kernel_l4_end() <= l4i && pei_valid(l4i) ==> pt.spec_resolve_mapping_l4(l4i) is None
        }),
        crate::kernel::step_boundary_holdings::process_objects_kept(entry, mid, actor),
        kill_retire_commit_eof_transition_framing(entry, mid, post, cpu_id, target, parent_ptr, ctn_ptr, allc_ptr),
        mid.allc_4k_mp.spec_index(allc_ptr).quota.wlocked_by_thread(actor),
        mid.allc_4k_mp.spec_index(allc_ptr).cpu_caches.spec_index(cpu_id).view().wlocked_by_thread(actor),
        forall|p: PageIndex| #![trigger mid.pg_arr.spec_index(p).view().locking_thread()]
            index_valid(NUM_PAGES, p) && kill_retire_pages(entry, target).to_set().contains(p) ==> mid.pg_arr.spec_index(p).view().wlocked_by_thread(actor),
        crate::kernel::step_boundary_holdings::table_roots_kept(entry, mid, actor),
    ensures
        crate::kernel::other_threads_holdings_kept(entry, post, actor),
{
    assert(crate::kernel::other_threads_holdings_kept(entry, post, actor)) by {
        reveal(kill_retire_commit_eof_transition_framing);
        crate::kernel::kernel_invariant_implies_other_threads_holdings_kept_reflexive(entry, actor);
        assert(crate::kernel::step_boundary_holdings::allocator_4k_kept(entry, post, actor)) by {
            reveal(kill_retire_eof_transition_framing);
        };
        assert(crate::kernel::step_boundary_holdings::table_owners_and_windows_kept(entry, post, actor)) by {
            reveal(kill_retire_eof_transition_framing);
            process_pagetable_wf_process_at(entry.prc_mp, entry.pt_mp, target);
        };
        assert(crate::kernel::step_boundary_holdings::table_roots_kept(entry, post, actor)) by {
            assert({
                &&& post.cpu_set_mp == mid.cpu_set_mp
                &&& post.pt_mp == mid.pt_mp
                &&& post.it_mp == mid.it_mp
                &&& post.irt == mid.irt
                &&& post.iommu_tlb == mid.iommu_tlb
            }) by {
                reveal(kill_retire_eof_transition_framing);
            };
        };
        assert(crate::kernel::step_boundary_holdings::cpu_and_page_slots_kept(entry, post, actor)) by {
            reveal(kill_retire_eof_transition_framing);
            broadcast use cpu_op_wf_at;
            broadcast use container_owned_pages_wf_backward_at;
        };
        reveal(kill_retire_eof_transition_framing);
        reveal(crate::kernel::other_threads_holdings_kept);
    };
}

} // verus!
