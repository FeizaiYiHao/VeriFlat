use vstd::prelude::*;
use crate::*;

verus! {
/// Transfers one staged 4K page from the parent container's ownership set to
/// the child container's. Only that page entry and the two containers change.
#[verifier::opaque]
pub open spec fn transfer_staged_4k_page_to_child_container_eof_transition_framing(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr) -> bool {
    let pg_idx = page_ptr2page_index(pg_ptr);
    let old_page = pre.pg_arr.spec_index(pg_idx).view();
    let new_page = post.pg_arr.spec_index(pg_idx).view();
    &&& post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, ..pre })
    &&& post.pg_arr.entries_unchanged_except(&pre.pg_arr, pg_idx)
    &&& forall|j: PageIndex|
        #![trigger pre.pg_arr.spec_index(j).view().view().state]
        #![trigger post.pg_arr.spec_index(j).view().view().state]
        index_valid(NUM_PAGES, j) ==> {
            &&& post.pg_arr.spec_index(j).view().view().state == pre.pg_arr.spec_index(j).view().view().state
            &&& post.pg_arr.spec_index(j).view().view().mappings() == pre.pg_arr.spec_index(j).view().view().mappings()
            &&& (j != pg_idx ==> post.pg_arr.spec_index(j).view().view().owning_ctn == pre.pg_arr.spec_index(j).view().view().owning_ctn)
        }
    &&& new_page.is_init() == old_page.is_init()
    &&& new_page.view_rodata() == old_page.view_rodata()
    &&& new_page.view_ghost() == old_page.view_ghost()
    &&& new_page.locking_thread() == old_page.locking_thread()
    &&& new_page.being_killed() == old_page.being_killed()
    &&& new_page.view() == (Page { owning_ctn: child, ..old_page.view() })
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr|
        #![trigger pre.ctn_mp.spec_index(c)]
        #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let old_container = pre.ctn_mp.spec_index(c);
            let new_container = post.ctn_mp.spec_index(c);
            &&& post.ctn_mp.view().spec_index(c).is_init() == pre.ctn_mp.view().spec_index(c).is_init()
            &&& post.ctn_mp.view().spec_index(c).addr() == pre.ctn_mp.view().spec_index(c).addr()
            &&& (c != parent && c != child ==> new_container == old_container)
            &&& (c == parent || c == child ==> {
                &&& new_container.is_init() == old_container.is_init()
                &&& new_container.view_rodata() == old_container.view_rodata()
                &&& new_container.view_ghost() == old_container.view_ghost()
                &&& new_container.locking_thread() == old_container.locking_thread()
                &&& new_container.being_killed() == old_container.being_killed()
                &&& new_container.killer_info() == old_container.killer_info()
                &&& new_container.control() == old_container.control()
                &&& new_container.view() == (Container {
                    owned_pgs: Ghost(if c == parent { old_container.view().owned_pgs.view().remove(pg_ptr) } else { old_container.view().owned_pgs.view().insert(pg_ptr) }),
                    ..old_container.view()
                })
            })
        }
}

/// The transfer changes no container's subtree set.
proof fn staged_4k_page_container_transfer_eof_subtree_sets_kept(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr)
    requires transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
    ensures
        forall|c: RwLockContainerPtr, sub: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c).view_ghost().subtree_set.view().contains(sub)]
            pre.ctn_mp.dom().contains(c) ==> post.ctn_mp.spec_index(c).view_ghost().subtree_set.view().contains(sub) == pre.ctn_mp.spec_index(c).view_ghost().subtree_set.view().contains(sub),
{
    reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing);
}

/// The transfer moves `pg_ptr` from the parent's owned pages to the child's; every other container keeps its owned pages.
proof fn staged_4k_page_container_transfer_eof_owned_pages_moved(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr)
    requires transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
    ensures
        forall|c: RwLockContainerPtr, p: PagePtr| #![trigger post.ctn_mp.spec_index(c).view().owned_pgs.view().contains(p)]
            pre.ctn_mp.dom().contains(c) ==> (post.ctn_mp.spec_index(c).view().owned_pgs.view().contains(p) <==> if c == parent {
                pre.ctn_mp.spec_index(c).view().owned_pgs.view().contains(p) && p != pg_ptr
            } else if c == child {
                pre.ctn_mp.spec_index(c).view().owned_pgs.view().contains(p) || p == pg_ptr
            } else {
                pre.ctn_mp.spec_index(c).view().owned_pgs.view().contains(p)
            }),
{
    reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing);
}

proof fn staged_4k_page_container_transfer_eof_container_tree(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        parent != child,
        pre.ctn_mp.dom().contains(parent),
        pre.ctn_mp.dom().contains(child),
        pre.ctn_mp.spec_index(parent).view().owned_pgs.view().contains(pg_ptr),
        pre.ctn_mp.spec_index(child).view_rodata().view().parent == Some(parent),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == parent,
        transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
        post.subsystems_inv(),
    ensures
        container_tree_wf(post.rt_ctn, post.ctn_mp),
{
    hide(Seq::contains);
    reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing);
    assert(container_root_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_root_wf); };
    assert(container_children_parent_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_children_parent_wf); };
    assert(container_linkedlist_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_linkedlist_wf); };
    assert(container_uppertree_seq_parent_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_uppertree_seq_parent_wf); };
    assert(container_subtree_set_wf(post.rt_ctn, post.ctn_mp)) by {
        staged_4k_page_container_transfer_eof_subtree_sets_kept(pre, post, pg_ptr, staging_thrd_ptr, parent, child); reveal(container_subtree_set_wf);
    };
    assert(container_uppertree_seq_wf(post.rt_ctn, post.ctn_mp)) by { reveal(container_uppertree_seq_wf); };
}

proof fn staged_4k_page_container_transfer_eof_process_management_inv(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        parent != child,
        pre.ctn_mp.dom().contains(parent),
        pre.ctn_mp.dom().contains(child),
        pre.ctn_mp.spec_index(parent).view().owned_pgs.view().contains(pg_ptr),
        pre.ctn_mp.spec_index(child).view_rodata().view().parent == Some(parent),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == parent,
        transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
        post.subsystems_inv(),
    ensures post.process_management_inv(),
{
    reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing);
    staged_4k_page_container_transfer_eof_container_tree(pre, post, pg_ptr, staging_thrd_ptr, parent, child);
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by {
        assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); };
        assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_tree_wf); };
        assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
        assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
        assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
        assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
        assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { container_cpu_offline_flags_wf_preserved_for_flags_owner_eq(pre.ctn_mp, post.ctn_mp, pre.cpu_offline_mp, post.cpu_offline_mp); };
        assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { container_cpu_wf_preserved_for_container_cpu_fields_eq(pre.ctn_mp, post.ctn_mp, post.cpu_set_mp, post.cpu_arr); reveal(container_thread_wf); reveal(process_thread_wf); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by {
            reveal(container_endpoint_wf);
            reveal(thread_endpoint_descriptors_wf);
            reveal(thread_endpoint_queue_wf);
            container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp);
        };
        assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
        assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
        assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { reveal(container_thread_wf); thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    };
}

/// The transferred page keeps its staging thread, which write-holds the live child container that now owns the page; every other page keeps its owner.
proof fn staged_4k_page_container_transfer_eof_page_object_owner(
    pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr,
)
    requires
        page_object_owner_wf(pre.ctn_mp, pre.thrd_mp, pre.pg_arr),
        container_owned_pages_wf(pre.ctn_mp, pre.pg_arr),
        page_ptr_valid(pg_ptr),
        parent != child,
        pre.ctn_mp.dom().contains(parent),
        pre.ctn_mp.dom().contains(child),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == parent,
        transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
        pre.ctn_mp.spec_index(child).locking_thread() is Write,
        pre.thrd_mp.spec_index(staging_thrd_ptr).locking_thread() is Write,
        pre.ctn_mp.spec_index(child).locking_thread()->Write_thrd_id == pre.thrd_mp.spec_index(staging_thrd_ptr).locking_thread()->Write_thrd_id,
        !pre.ctn_mp.spec_index(child).being_killed(),
    ensures page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
{
    reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing);
    reveal(page_object_owner_wf); reveal(container_owned_pages_wf);
}

/// The transferred page leaves the parent's owned pages for the child's and names the child as its owner.
proof fn staged_4k_page_container_transfer_eof_owned_pages_forward(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        parent != child,
        pre.ctn_mp.dom().contains(parent),
        pre.ctn_mp.dom().contains(child),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == parent,
        transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
    ensures container_owned_pages_container2page_wf(post.ctn_mp, post.pg_arr),
{
    reveal(container_objects_wf); reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing); reveal(container_owned_pages_wf); }

proof fn staged_4k_page_container_transfer_eof_owned_pages_backward(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        parent != child,
        pre.ctn_mp.dom().contains(parent),
        pre.ctn_mp.dom().contains(child),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == parent,
        transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
    ensures container_owned_pages_page2container_wf(post.ctn_mp, post.pg_arr),
{ reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing); reveal(container_owned_pages_wf); }

/// The transferred Owned4k page lies in no 2M region, so no 2M region gains or loses a listed member.
proof fn staged_4k_page_container_transfer_eof_owned_pages_2m_region(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        parent != child,
        pre.ctn_mp.dom().contains(parent),
        pre.ctn_mp.dom().contains(child),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == parent,
        transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
    ensures container_owned_pages_2m_region_wf(post.ctn_mp, post.pg_arr),
{
    staged_4k_page_container_transfer_eof_owned_pages_moved(pre, post, pg_ptr, staging_thrd_ptr, parent, child);
    reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing); reveal(container_owned_pages_wf); reveal(hugepage_2m_wf);
}

/// The transferred Owned4k page lies in no 1G region, so no 1G region gains or loses a listed member.
proof fn staged_4k_page_container_transfer_eof_owned_pages_1g_region(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        parent != child,
        pre.ctn_mp.dom().contains(parent),
        pre.ctn_mp.dom().contains(child),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == parent,
        transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
    ensures container_owned_pages_1g_region_wf(post.ctn_mp, post.pg_arr),
{ reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing); reveal(container_owned_pages_wf); reveal(hugepage_1g_wf); }

pub(super) proof fn staged_4k_page_container_transfer_eof_inv(pre: KernelK, post: KernelK, pg_ptr: PagePtr, staging_thrd_ptr: RwLockThreadPtr, parent: RwLockContainerPtr, child: RwLockContainerPtr)
    requires
        pre.inv(),
        page_ptr_valid(pg_ptr),
        parent != child,
        pre.ctn_mp.dom().contains(parent),
        pre.ctn_mp.dom().contains(child),
        pre.ctn_mp.spec_index(parent).view().owned_pgs.view().contains(pg_ptr),
        pre.ctn_mp.spec_index(child).view_rodata().view().parent == Some(parent),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == parent,
        transfer_staged_4k_page_to_child_container_eof_transition_framing(pre, post, pg_ptr, staging_thrd_ptr, parent, child),
        post.pg_arr.inv(),
        pre.ctn_mp.spec_index(child).locking_thread() is Write,
        pre.thrd_mp.spec_index(staging_thrd_ptr).locking_thread() is Write,
        pre.ctn_mp.spec_index(child).locking_thread()->Write_thrd_id == pre.thrd_mp.spec_index(staging_thrd_ptr).locking_thread()->Write_thrd_id,
        !pre.ctn_mp.spec_index(child).being_killed(),
    ensures
        post.inv(),
        post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, ..pre }),
        post.pg_arr.entries_unchanged_except(&pre.pg_arr, page_ptr2page_index(pg_ptr)),
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state,
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().owning_ctn == child,
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().being_killed() == pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().being_killed(),
        post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread() == pre.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().locking_thread(),
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
            pre.ctn_mp.dom().contains(c) && c != parent && c != child ==> post.ctn_mp.spec_index(c) == pre.ctn_mp.spec_index(c),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
            c == parent || c == child ==> {
                &&& post.ctn_mp.spec_index(c).is_init() == pre.ctn_mp.spec_index(c).is_init()
                &&& post.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
                &&& post.ctn_mp.spec_index(c).view_ghost() == pre.ctn_mp.spec_index(c).view_ghost()
                &&& post.ctn_mp.spec_index(c).locking_thread() == pre.ctn_mp.spec_index(c).locking_thread()
                &&& post.ctn_mp.spec_index(c).being_killed() == pre.ctn_mp.spec_index(c).being_killed()
                &&& post.ctn_mp.spec_index(c).killer_info() == pre.ctn_mp.spec_index(c).killer_info()
                &&& post.ctn_mp.spec_index(c).view() == (Container { owned_pgs: post.ctn_mp.spec_index(c).view().owned_pgs, ..pre.ctn_mp.spec_index(c).view() })
            },
        post.ctn_mp.spec_index(parent).view().owned_pgs.view() == pre.ctn_mp.spec_index(parent).view().owned_pgs.view().remove(pg_ptr),
        post.ctn_mp.spec_index(child).view().owned_pgs.view() == pre.ctn_mp.spec_index(child).view().owned_pgs.view().insert(pg_ptr),
{
    reveal(transfer_staged_4k_page_to_child_container_eof_transition_framing);
    assert(page_array_wf(post.pg_arr)) by { reveal(page_array_wf); reveal(Page::mappings_va_valid); };
    assert(container_tree_fields_wf(post.ctn_mp)) by { reveal(container_tree_fields_wf); reveal(container_objects_wf); };
    assert(container_objects_wf(post.ctn_mp)) by { reveal(container_objects_wf); };
    assert(post.memory_management_inv()) by {
        assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
            allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
            allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
            allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
        };
        assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by {
            staged_4k_page_container_transfer_eof_owned_pages_forward(pre, post, pg_ptr, staging_thrd_ptr, parent, child);
            staged_4k_page_container_transfer_eof_owned_pages_backward(pre, post, pg_ptr, staging_thrd_ptr, parent, child);
            staged_4k_page_container_transfer_eof_owned_pages_2m_region(pre, post, pg_ptr, staging_thrd_ptr, parent, child);
            staged_4k_page_container_transfer_eof_owned_pages_1g_region(pre, post, pg_ptr, staging_thrd_ptr, parent, child);
            reveal(container_owned_pages_wf);
        };
        assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
        staged_4k_page_container_transfer_eof_page_object_owner(pre, post, pg_ptr, staging_thrd_ptr, parent, child);
        assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
        assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
        assert(page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
            reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf); reveal(pagetable_objects_wf); reveal(pagetable_lower_wf);
        };
        assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
        assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf); };
        assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
        assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
        assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_pages_wf_preserved_for_page_state_eq(pre.prc_mp, post.prc_mp, pre.pg_arr, post.pg_arr); };
        assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { pagetable_pages_wf_preserved_for_page_state_eq(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), pre.pg_arr, post.pg_arr); };
        assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
        assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
        assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { cpu_set_pages_wf_preserved_for_page_state_eq(pre.cpu_set_mp, post.cpu_set_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
        assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
        assert(container_allocator_quota_sum_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
            reveal(container_allocator_quota_sum_4k_wf); reveal(container_allocator_quota_sum_2m_wf); reveal(container_allocator_quota_sum_1g_wf);
        };
        assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { container_allocator_wf_preserved_for_owner_eq(pre.ctn_mp, post.ctn_mp, pre.allc_4k_mp, post.allc_4k_mp, pre.allc_2m_mp, post.allc_2m_mp, pre.allc_1g_mp, post.allc_1g_mp); };
        assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); };
        assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by { container_allocator_free_4k_page_wf_preserved_for_nonfree_page_change(post.allc_4k_mp, pre.pg_arr, post.pg_arr, page_ptr2page_index(pg_ptr)); };
        assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by { container_allocator_free_2m_page_wf_preserved_for_nonfree_page_change(post.allc_2m_mp, pre.pg_arr, post.pg_arr, page_ptr2page_index(pg_ptr)); };
        assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by { container_allocator_free_1g_page_wf_preserved_for_nonfree_page_change(post.allc_1g_mp, pre.pg_arr, post.pg_arr, page_ptr2page_index(pg_ptr)); };
        assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); };
        assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by { reveal(pci_bar_pages_unavailable_wf); };
    };
    staged_4k_page_container_transfer_eof_process_management_inv(pre, post, pg_ptr, staging_thrd_ptr, parent, child);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(container_cpu_wf);
    };
}
}
