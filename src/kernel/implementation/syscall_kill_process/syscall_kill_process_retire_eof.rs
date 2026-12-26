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
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc is Some,
        pre.prc_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc->Some_0),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc->Some_0 != target,
        !pre.prc_mp.spec_index(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc->Some_0).view().zombie,
        pre.prc_mp.dom().contains(target),
        pre.prc_mp.spec_index(target).locking_thread() is Write,
        pre.prc_mp.spec_index(target).being_killed(),
        pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().children.view().len() == 0,
        pre.prc_mp.spec_index(target).view().owned_thrds.view().len() == 0,
        pre.prc_mp.spec_index(target).view_rodata().view().parent == Some(parent_ptr),
        pre.prc_mp.spec_index(target).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.dom().contains(parent_ptr),
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(parent_ptr).view().children.wf(),
        post.prc_mp.spec_index(parent_ptr).view().children.view().no_duplicates(),
        !post.prc_mp.spec_index(parent_ptr).view().children.view().contains(parent_ptr),
        parent_ptr != target,
        pre.prc_mp.spec_index(target).view().uppertree_seq.view().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view().children.map().dom().contains(pre.prc_mp.spec_index(target).view().parent_linkedlist_node.addr()),
        pre.prc_mp.spec_index(parent_ptr).view().children.map().spec_index(pre.prc_mp.spec_index(target).view().parent_linkedlist_node.addr()) == target,
        pre.pt_mp.dom().contains(pre.prc_mp.spec_index(target).view().pt_ptr),
        pre.pt_mp.spec_index(pre.prc_mp.spec_index(target).view().pt_ptr).locking_thread() is Write,
        kill_retire_tables_emptied(pre, target),
        pre.prc_mp.spec_index(target).view().it_ptr is Some ==> pre.it_mp.dom().contains(pre.prc_mp.spec_index(target).view().it_ptr->Some_0) && pre.it_mp.spec_index(pre.prc_mp.spec_index(target).view().it_ptr->Some_0).locking_thread() is Write,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        kill_retire_pages(pre, target).no_duplicates(),
        page_array_wf(post.pg_arr),
        container_objects_wf(post.ctn_mp),
        pagetable_objects_wf(post.pt_mp),
        pagetable_lower_wf(post.pt_mp, post.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view()),
        pagetable_lower_backup_wf(post.pt_mp, post.pt_lower.view()),
        iommu_table_objects_wf(post.it_mp),
        post.allc_4k_mp.perms_wf(),
        post.allc_4k_mp.spec_index(allc_ptr).wf(),
        pre.prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.process_lock_map(), target, TypedLockMode::Write),
        forall|d: RwLockProcessPtr| #![trigger lctx.process_lock_map().dom().contains(d)] lctx.process_lock_map().dom().contains(d) && pre.prc_mp.spec_index(d).killer_info() is Some
            ==> pre.prc_mp.spec_index(d).killer_info()->Some_0.prc_ptr != target && pre.prc_mp.spec_index(d).view_rodata().view().owning_ctn == ctn_ptr,
        pre.ctn_mp.typed_lock_map_aligned(lctx.container_lock_map(), lctx.thread_id()),
        forall|c: RwLockContainerPtr| #![trigger lctx.container_lock_map().dom().contains(c)] lctx.container_lock_map().dom().contains(c) && pre.ctn_mp.spec_index(c).killer_info() is Some
            ==> pre.ctn_mp.spec_index(c).killer_info()->Some_0.prc_ptr != target,
        pre.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        forall|t: RwLockThreadPtr| #![trigger lctx.thread_lock_map().dom().contains(t)] lctx.thread_lock_map().dom().contains(t) ==> !pre.thrd_mp.spec_index(t).being_killed(),
    ensures
        post.inv(),
{
    reveal(LockedMap::typed_lock_map_aligned);
    assert(process_objects_wf(post.prc_mp)) by {
        reveal(kill_retire_eof_transition_framing);
        reveal(process_objects_wf);
        reveal(process_tree_fields_wf);
        process_objects_wf_at(pre.prc_mp, pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc->Some_0);
    };
    kernel_inv_implies_kill_retire_pages_held_allocated_4k_and_uncached(pre, target, kill_retire_pages(pre, target).to_set(), allc_ptr, cpu_id);
    kill_retire_eof_memory(pre, post, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_container_relations(pre, post, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_process_relations(pre, post, lctx, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_iommu(pre, post, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_tlb(pre, post, cpu_id, target, Some(parent_ptr), ctn_ptr, allc_ptr);
    kill_retire_eof_tree(pre, post, cpu_id, target, parent_ptr, ctn_ptr, allc_ptr);
    assert(post.pcid_counters_mp == pre.pcid_counters_mp && post.pcid_allc_mp == pre.pcid_allc_mp) by { reveal(kill_retire_eof_transition_framing); };
    assert(cpu_own_container_write_owner_wf(post.ctn_mp, post.cpu_arr)) by {
        reveal(kill_retire_eof_transition_framing); cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    };
    assert(idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp) && cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp)) by { reveal(kill_retire_eof_transition_framing); };
}
} // verus!
