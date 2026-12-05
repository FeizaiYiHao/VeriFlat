use vstd::prelude::*;
use crate::*;

verus! {
pub(super) proof fn thread_map_consume_staged_4k_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { quota_4k: post.spec_index(thrd_ptr).view().quota_4k,
            temp_alloc_cache_4k: post.spec_index(thrd_ptr).view().temp_alloc_cache_4k, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_set_reserved_pcid_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { reserved_pcid: post.spec_index(thrd_ptr).view().reserved_pcid, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_add_free_quota_pending_4k_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: post.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
            indirect_free_quota_pending_4k: post.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_clear_free_quota_pending_4k_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: post.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
            indirect_free_quota_pending_4k: post.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_refund_direct_free_quota_pending_4k_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { quota_4k: post.spec_index(thrd_ptr).view().quota_4k,
            direct_free_quota_pending_4k: post.spec_index(thrd_ptr).view().direct_free_quota_pending_4k, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_add_free_quota_pending_2m_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_2m: post.spec_index(thrd_ptr).view().direct_free_quota_pending_2m,
            indirect_free_quota_pending_2m: post.spec_index(thrd_ptr).view().indirect_free_quota_pending_2m, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_clear_free_quota_pending_2m_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_2m: post.spec_index(thrd_ptr).view().direct_free_quota_pending_2m,
            indirect_free_quota_pending_2m: post.spec_index(thrd_ptr).view().indirect_free_quota_pending_2m, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_refund_direct_free_quota_pending_2m_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { quota_2m: post.spec_index(thrd_ptr).view().quota_2m,
            direct_free_quota_pending_2m: post.spec_index(thrd_ptr).view().direct_free_quota_pending_2m, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_add_free_quota_pending_1g_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_1g: post.spec_index(thrd_ptr).view().direct_free_quota_pending_1g,
            indirect_free_quota_pending_1g: post.spec_index(thrd_ptr).view().indirect_free_quota_pending_1g, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_clear_free_quota_pending_1g_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_1g: post.spec_index(thrd_ptr).view().direct_free_quota_pending_1g,
            indirect_free_quota_pending_1g: post.spec_index(thrd_ptr).view().indirect_free_quota_pending_1g, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_refund_direct_free_quota_pending_1g_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { quota_1g: post.spec_index(thrd_ptr).view().quota_1g,
            direct_free_quota_pending_1g: post.spec_index(thrd_ptr).view().direct_free_quota_pending_1g, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_consume_new_container_staging_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { temp_alloc_cache_4k: post.spec_index(thrd_ptr).view().temp_alloc_cache_4k,
            temp_alloc_cache_2m: post.spec_index(thrd_ptr).view().temp_alloc_cache_2m, quota_4k: post.spec_index(thrd_ptr).view().quota_4k,
            quota_2m: post.spec_index(thrd_ptr).view().quota_2m, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn thread_map_set_endpoint_descriptor_eof_thread_perms_wf(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).being_killed() == pre.spec_index(thrd_ptr).being_killed(),
        post.spec_index(thrd_ptr).view_ghost() == pre.spec_index(thrd_ptr).view_ghost(),
        post.spec_index(thrd_ptr).view() == (Thread { endpoint_descriptors: post.spec_index(thrd_ptr).view().endpoint_descriptors, ..pre.spec_index(thrd_ptr).view() }),
    ensures thread_perms_wf(post),
{
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

pub(super) proof fn process_map_add_owned_thread_eof_process_perms_wf(pre: ProcessLockedMap, post: ProcessLockedMap, prc_ptr: RwLockProcessPtr)
    requires
        process_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, prc_ptr),
        post.spec_index(prc_ptr).inv(),
        post.spec_index(prc_ptr).view() == (Process { owned_threads: post.spec_index(prc_ptr).view().owned_threads, state: Ghost(ProcessState::Running), ..pre.spec_index(prc_ptr).view() }),
        post.spec_index(prc_ptr).view_rodata() == pre.spec_index(prc_ptr).view_rodata(),
        post.spec_index(prc_ptr).view_ghost() == pre.spec_index(prc_ptr).view_ghost(),
    ensures process_perms_wf(post),
{ reveal(process_perms_wf); }

pub(super) proof fn process_map_link_new_child_eof_process_perms_wf(pre: ProcessLockedMap, post: ProcessLockedMap, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr)
    requires
        process_perms_wf(pre),
        post.perms_wf(),
        post.dom() == pre.dom(),
        pre.dom().contains(parent_ptr),
        pre.dom().contains(child_ptr),
        parent_ptr != child_ptr,
        forall|ptr: RwLockProcessPtr| #![trigger post.spec_index(ptr)] pre.dom().contains(ptr) && ptr != parent_ptr && ptr != child_ptr ==> post.spec_index(ptr) == pre.spec_index(ptr),
        post.spec_index(child_ptr).inv(),
        post.spec_index(child_ptr).view() == (Process { parent_linkedlist_node: post.spec_index(child_ptr).view().parent_linkedlist_node, ..pre.spec_index(child_ptr).view() }),
        post.spec_index(child_ptr).view().parent_linkedlist_node.addr() == pre.spec_index(child_ptr).view().parent_linkedlist_node.addr(),
        post.spec_index(child_ptr).view_rodata() == pre.spec_index(child_ptr).view_rodata(),
        post.spec_index(child_ptr).killer_info() == pre.spec_index(child_ptr).killer_info(),
        post.spec_index(child_ptr).view_ghost() == pre.spec_index(child_ptr).view_ghost(),
        post.spec_index(parent_ptr).inv(),
        post.spec_index(parent_ptr).view() == (Process { children: post.spec_index(parent_ptr).view().children, ..pre.spec_index(parent_ptr).view() }),
        post.spec_index(parent_ptr).view().children.view() == pre.spec_index(parent_ptr).view().children.view().push(child_ptr),
        !pre.spec_index(parent_ptr).view().children.view().contains(child_ptr),
        post.spec_index(parent_ptr).view_rodata() == pre.spec_index(parent_ptr).view_rodata(),
        post.spec_index(parent_ptr).killer_info() == pre.spec_index(parent_ptr).killer_info(),
        post.spec_index(parent_ptr).view_ghost() == pre.spec_index(parent_ptr).view_ghost(),
    ensures process_perms_wf(post),
{ reveal(process_perms_wf); seq_push_absent_implies_no_duplicates_and_index_of::<RwLockProcessPtr>(); }

pub(super) proof fn process_map_unlink_child_eof_process_perms_wf(pre: ProcessLockedMap, post: ProcessLockedMap, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr)
    requires
        process_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, parent_ptr),
        post.spec_index(parent_ptr).inv(),
        post.spec_index(parent_ptr).view() == (Process { children: post.spec_index(parent_ptr).view().children, ..pre.spec_index(parent_ptr).view() }),
        post.spec_index(parent_ptr).view().children.view() == pre.spec_index(parent_ptr).view().children.view().remove_value(child_ptr),
        post.spec_index(parent_ptr).view().children.view().no_duplicates(),
        post.spec_index(parent_ptr).view_rodata() == pre.spec_index(parent_ptr).view_rodata(),
        post.spec_index(parent_ptr).killer_info() == pre.spec_index(parent_ptr).killer_info(),
        post.spec_index(parent_ptr).view_ghost() == pre.spec_index(parent_ptr).view_ghost(),
    ensures process_perms_wf(post),
{ reveal(process_perms_wf); no_duplicates_implies_remove_value_removes_only_that_value::<RwLockProcessPtr>(); }

pub(super) proof fn scheduler_map_enqueue_scheduled_thread_eof_scheduler_perms_wf(pre: SchedulerUnLockedMap, post: SchedulerUnLockedMap, sched_ptr: RwLockSchedulerPtr)
    requires
        scheduler_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, sched_ptr),
        post.spec_index(sched_ptr).inv(),
    ensures scheduler_perms_wf(post),
{ reveal(scheduler_perms_wf); }

pub(super) proof fn scheduler_map_remove_scheduled_thread_eof_scheduler_perms_wf(pre: SchedulerUnLockedMap, post: SchedulerUnLockedMap, sched_ptr: RwLockSchedulerPtr)
    requires
        scheduler_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, sched_ptr),
        post.spec_index(sched_ptr).inv(),
    ensures scheduler_perms_wf(post),
{ reveal(scheduler_perms_wf); }

pub(super) proof fn scheduler_map_move_shard_head_eof_scheduler_perms_wf(pre: SchedulerUnLockedMap, post: SchedulerUnLockedMap, sched_ptr: RwLockSchedulerPtr)
    requires
        scheduler_perms_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, sched_ptr),
        post.spec_index(sched_ptr).inv(),
    ensures scheduler_perms_wf(post),
{ reveal(scheduler_perms_wf); }

pub(super) proof fn scheduler_map_insert_new_4k_eof_scheduler_perms_wf(pre: SchedulerUnLockedMap, post: SchedulerUnLockedMap, sched_ptr: RwLockSchedulerPtr)
    requires
        post.perms_wf(),
        post.dom() =~= pre.dom().insert(sched_ptr),
        forall|ptr: RwLockSchedulerPtr| #![trigger post.spec_index(ptr)] pre.dom().contains(ptr) ==> post.spec_index(ptr) == pre.spec_index(ptr),
        post.spec_index(sched_ptr).inv(),
    ensures scheduler_perms_wf(pre) ==> scheduler_perms_wf(post),
{ reveal(scheduler_perms_wf); }

/// Closes the allocator invariants when `pcid_allocator_map_claim` found no free PCID and changed nothing.
pub(super) proof fn pcid_allocator_map_claim_eof_none(pre: PcidAllocatorLockedMap, post: PcidAllocatorLockedMap, allc_ptr: RwLockPcidAllocatorPtr)
    requires
        pcid_allocator_perms_wf(pre),
        pcid_allocator_free_stack_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, allc_ptr),
        post.dom() == pre.dom(),
        post.spec_index(allc_ptr).view() == pre.spec_index(allc_ptr).view(),
        post.spec_index(allc_ptr).view_ghost() == pre.spec_index(allc_ptr).view_ghost(),
        post.spec_index(allc_ptr).inv(),
    ensures
        pcid_allocator_perms_wf(post),
        pcid_allocator_free_stack_wf(post),
{ reveal(pcid_allocator_perms_wf); reveal(pcid_allocator_free_stack_wf); }

/// Closes the allocator invariants after `pcid_allocator_map_claim` popped `pcid` and reserved it for `thrd_ptr`.
pub(super) proof fn pcid_allocator_map_claim_eof(pre: PcidAllocatorLockedMap, post: PcidAllocatorLockedMap, allc_ptr: RwLockPcidAllocatorPtr, thrd_ptr: RwLockThreadPtr, pcid: Pcid)
    requires
        pcid_allocator_perms_wf(pre),
        pcid_allocator_free_stack_wf(pre),
        pre.dom().contains(allc_ptr),
        post.perms_wf(),
        post.unchanged_except(&pre, allc_ptr),
        post.dom() == pre.dom(),
        post.spec_index(allc_ptr).inv(),
        pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID,
        pcid == pre.spec_index(allc_ptr).view().free_stack.view().last(),
        pre.spec_index(allc_ptr).view().free_stack.view().len() > 0,
        post.spec_index(allc_ptr).view().free_stack.view() == pre.spec_index(allc_ptr).view().free_stack.view().drop_last(),
        !post.spec_index(allc_ptr).view().free_stack.view().contains(pcid),
        forall|q: Pcid| #![trigger post.spec_index(allc_ptr).view().free_stack.view().contains(q)] #![trigger pre.spec_index(allc_ptr).view().free_stack.view().contains(q)]
            pre.spec_index(allc_ptr).view().free_stack.view().contains(q) <==> q == pcid || post.spec_index(allc_ptr).view().free_stack.view().contains(q),
        post.spec_index(allc_ptr).view_ghost().reserve_ensures(&pre.spec_index(allc_ptr).view_ghost(), pcid, thrd_ptr),
    ensures
        pcid_allocator_perms_wf(post),
        pcid_allocator_free_stack_wf(post),
        pre.spec_index(allc_ptr).view_ghost().holders[pcid as int].is_empty(),
        !pre.spec_index(allc_ptr).view_ghost().reserved.dom().contains(pcid),
{ reveal(pcid_allocator_perms_wf); reveal(pcid_allocator_free_stack_wf); }

/// Closes the allocator invariants after `pcid_allocator_map_take_reservation` made `prc_ptr` the holder of the reserved `pcid`.
pub(super) proof fn pcid_allocator_map_take_reservation_eof(pre: PcidAllocatorLockedMap, post: PcidAllocatorLockedMap, allc_ptr: RwLockPcidAllocatorPtr, prc_ptr: RwLockProcessPtr, pcid: Pcid)
    requires
        pcid_allocator_perms_wf(pre),
        pcid_allocator_free_stack_wf(pre),
        pre.dom().contains(allc_ptr),
        pre.spec_index(allc_ptr).view_ghost().reserved.dom().contains(pcid),
        post.perms_wf(),
        post.unchanged_except(&pre, allc_ptr),
        post.dom() == pre.dom(),
        post.spec_index(allc_ptr).view() == pre.spec_index(allc_ptr).view(),
        post.spec_index(allc_ptr).inv(),
        post.spec_index(allc_ptr).view_ghost().take_reservation_ensures(&pre.spec_index(allc_ptr).view_ghost(), pcid, prc_ptr),
    ensures
        pcid_allocator_perms_wf(post),
        pcid_allocator_free_stack_wf(post),
{
    reveal(pcid_allocator_perms_wf);
    reveal(pcid_allocator_free_stack_wf);
    assert(set![prc_ptr].len() == 1) by { assert(set![prc_ptr] =~= Set::<RwLockProcessPtr>::empty().insert(prc_ptr)); };
}

/// Re-establish the allocator header permissions after returning a PCID.
pub(super) proof fn pcid_allocator_map_release_last_holder_eof(
    pre: PcidAllocatorLockedMap, post: PcidAllocatorLockedMap, allc_ptr: RwLockPcidAllocatorPtr,
)
    requires
        pcid_allocator_perms_wf(pre),
        pre.dom().contains(allc_ptr),
        post.perms_wf(),
        post.unchanged_except(&pre, allc_ptr),
        post.dom() == pre.dom(),
        post.spec_index(allc_ptr).inv(),
    ensures pcid_allocator_perms_wf(post),
{ reveal(pcid_allocator_perms_wf); }

/// Closes the allocator invariants after `pcid_allocator_map_release` pushed `pcid` and `prc_ptr`, its only holder, released it.
pub(super) proof fn pcid_allocator_map_release_eof(pre: PcidAllocatorLockedMap, post: PcidAllocatorLockedMap, allc_ptr: RwLockPcidAllocatorPtr, prc_ptr: RwLockProcessPtr, pcid: Pcid)
    requires
        pcid_allocator_perms_wf(pre),
        pcid_allocator_free_stack_wf(pre),
        pre.dom().contains(allc_ptr),
        pcid_valid(pcid),
        pre.spec_index(allc_ptr).view_ghost().holders[pcid as int].contains(prc_ptr),
        post.perms_wf(),
        post.unchanged_except(&pre, allc_ptr),
        post.dom() == pre.dom(),
        post.spec_index(allc_ptr).inv(),
        post.spec_index(allc_ptr).view().free_stack.view() == pre.spec_index(allc_ptr).view().free_stack.view().push(pcid),
        forall|q: Pcid| #![trigger post.spec_index(allc_ptr).view().free_stack.view().contains(q)] #![trigger pre.spec_index(allc_ptr).view().free_stack.view().contains(q)]
            post.spec_index(allc_ptr).view().free_stack.view().contains(q) <==> q == pcid || pre.spec_index(allc_ptr).view().free_stack.view().contains(q),
        post.spec_index(allc_ptr).view_ghost().release_ensures(&pre.spec_index(allc_ptr).view_ghost(), pcid),
    ensures
        pcid_allocator_perms_wf(post),
        pcid_allocator_free_stack_wf(post),
        pre.spec_index(allc_ptr).view_ghost().holders[pcid as int] == set![prc_ptr],
{
    reveal(pcid_allocator_perms_wf);
    reveal(pcid_allocator_free_stack_wf);
    let h = pre.spec_index(allc_ptr).view_ghost().holders[pcid as int];
    assert(h =~= set![prc_ptr]) by {
        assert(h.remove(prc_ptr).len() == 0);
        assert(h.remove(prc_ptr) =~= Set::empty()) by { h.remove(prc_ptr).lemma_len0_is_empty(); };
    };
}

pub(super) proof fn pcid_allocator_map_insert_new_2m_eof_pcid_allocator_perms_wf(pre: PcidAllocatorLockedMap, post: PcidAllocatorLockedMap, allc_ptr: RwLockPcidAllocatorPtr)
    requires
        post.perms_wf(),
        post.dom() =~= pre.dom().insert(allc_ptr),
        forall|ptr: RwLockPcidAllocatorPtr| #![trigger post.spec_index(ptr)] pre.dom().contains(ptr) ==> post.spec_index(ptr) == pre.spec_index(ptr),
        post.spec_index(allc_ptr).inv(),
    ensures pcid_allocator_perms_wf(pre) ==> pcid_allocator_perms_wf(post),
{ reveal(pcid_allocator_perms_wf); }

pub(super) proof fn cpu_set_map_insert_new_4k_eof_cpu_set_perms_wf(pre: CpuSetLockedMap, post: CpuSetLockedMap, cpu_set_ptr: RwLockCpuSetPtr)
    requires
        post.perms_wf(),
        post.dom() =~= pre.dom().insert(cpu_set_ptr),
        forall|ptr: RwLockCpuSetPtr| #![trigger post.spec_index(ptr)] pre.dom().contains(ptr) ==> post.spec_index(ptr) == pre.spec_index(ptr),
        post.spec_index(cpu_set_ptr).inv(),
    ensures cpu_set_perms_wf(pre) ==> cpu_set_perms_wf(post),
{ reveal(cpu_set_perms_wf); }

pub(super) proof fn endpoint_map_insert_new_4k_eof_endpoint_perms_wf(pre: EndpointLockedMap, post: EndpointLockedMap, ep_ptr: RwLockEndpointPtr)
    requires
        post.perms_wf(),
        post.dom() =~= pre.dom().insert(ep_ptr),
        forall|ptr: RwLockEndpointPtr| #![trigger post.spec_index(ptr)] pre.dom().contains(ptr) ==> post.spec_index(ptr) == pre.spec_index(ptr),
        post.spec_index(ep_ptr).inv(),
    ensures endpoint_perms_wf(pre) ==> endpoint_perms_wf(post),
{ reveal(endpoint_perms_wf); }

pub(super) proof fn container_map_unlink_child_eof_container_perms_wf(pre: ContainerLockedMap, post: ContainerLockedMap, parent_ptr: RwLockContainerPtr, child_ptr: RwLockContainerPtr)
    requires
        container_perms_wf(pre),
        post.perms_wf(),
        post.dom() == pre.dom(),
        pre.dom().contains(parent_ptr),
        forall|c: RwLockContainerPtr| #![trigger post.spec_index(c)]
            pre.dom().contains(c) ==> {
                &&& post.spec_index(c).is_init() == pre.spec_index(c).is_init()
                &&& post.spec_index(c).view_rodata() == pre.spec_index(c).view_rodata()
                &&& post.spec_index(c).view().uppertree_seq == pre.spec_index(c).view().uppertree_seq
                &&& post.spec_index(c).locking_thread() == pre.spec_index(c).locking_thread()
                &&& post.spec_index(c).killer_info() == pre.spec_index(c).killer_info()
                &&& post.spec_index(c).control() == pre.spec_index(c).control()
                &&& post.spec_index(c).view().root_process_removed == pre.spec_index(c).view().root_process_removed
                &&& post.spec_index(c).view_ghost().owned_processes == pre.spec_index(c).view_ghost().owned_processes
                &&& c != parent_ptr ==> post.spec_index(c).view() == pre.spec_index(c).view()
            },
        post.spec_index(parent_ptr).inv(),
        post.spec_index(parent_ptr).view().children.view() == pre.spec_index(parent_ptr).view().children.view().remove_value(child_ptr),
        post.spec_index(parent_ptr).view().children.view().no_duplicates(),
        post.spec_index(parent_ptr).view().parent_linkedlist_node.addr() == pre.spec_index(parent_ptr).view().parent_linkedlist_node.addr(),
    ensures container_perms_wf(post),
{ reveal(container_perms_wf); reveal(container_tree_fields_wf); no_duplicates_implies_remove_value_removes_only_that_value::<RwLockContainerPtr>(); }

pub(super) proof fn process_subsystem_create_scheduled_thread_eof_process_thread_wf(
    pre_process: ProcessLockedMap, post_process: ProcessLockedMap, pre_thread: ThreadLockedMap,
    post_thread: ThreadLockedMap, pre_scheduler: SchedulerUnLockedMap,
    post_scheduler: SchedulerUnLockedMap, pre_lctx: &LocalContext, post_lctx: &LocalContext,
    pg_ptr: PagePtr, prc_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, thread_value: Thread, process_node_addr: usize, sched_node_addr: usize,
)
    requires
        process_thread_wf(pre_process, pre_thread),
        process_perms_wf(post_process),
        pre_process.dom().contains(prc_ptr),
        !pre_process.spec_index(prc_ptr).view().zombie,
        !pre_process.spec_index(prc_ptr).view().owned_threads.view().contains(pg_ptr),
        process_subsystem_create_scheduled_thread_eof_transition_framing(pre_process, post_process, pre_thread, post_thread, pre_scheduler, post_scheduler, pre_lctx, post_lctx,
            pg_ptr, prc_ptr, staging_thrd_ptr, sched_ptr, cpu_id, thread_value, process_node_addr, sched_node_addr),
        !pre_thread.dom().contains(pg_ptr),
        pg_ptr != staging_thrd_ptr,
        !pre_process.spec_index(prc_ptr).view().owned_threads.dom().contains(process_node_addr),
        !pre_process.spec_index(prc_ptr).view().owned_threads.map().dom().contains(process_node_addr),
        thread_value.owning_proc == prc_ptr,
        thread_value.process_depth == pre_process.spec_index(prc_ptr).view_rodata().view().depth,
        thread_value.owning_container == pre_process.spec_index(prc_ptr).view_rodata().view().owning_container,
        thread_value.container_depth == pre_process.spec_index(prc_ptr).view_rodata().view().container_depth,
        thread_value.proc_pagetable_ptr == pre_process.spec_index(prc_ptr).view().pagetable,
        thread_value.proc_linkedlist_node.addr() == process_node_addr,
        !thread_value.proc_linkedlist_node.is_init(),
    ensures
        process_thread_wf(post_process, post_thread),
{
    reveal(process_subsystem_create_scheduled_thread_eof_transition_framing);
    reveal(process_thread_wf);
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
}

pub(super) proof fn process_subsystem_create_scheduled_thread_eof_scheduler_wf(
    ctn_mp: ContainerLockedMap, pre_process: ProcessLockedMap, post_process: ProcessLockedMap,
    pre_thread: ThreadLockedMap, post_thread: ThreadLockedMap, pre_scheduler: SchedulerUnLockedMap,
    post_scheduler: SchedulerUnLockedMap, pre_lctx: &LocalContext, post_lctx: &LocalContext,
    pg_ptr: PagePtr, prc_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, thread_value: Thread, process_node_addr: usize, sched_node_addr: usize,
)
    requires
        container_thread_scheduler_wf(ctn_mp, pre_thread, pre_scheduler),
        container_thread_wf(ctn_mp, pre_thread),
        container_scheduler_wf(ctn_mp, pre_scheduler),
        ctn_mp.dom().contains(ctn_ptr),
        pre_scheduler.dom().contains(sched_ptr),
        index_valid(NUM_CPUS, cpu_id),
        !pre_scheduler.spec_index(sched_ptr).shard(cpu_id).queue.view().contains(pg_ptr),
        process_subsystem_create_scheduled_thread_eof_transition_framing(pre_process, post_process, pre_thread, post_thread, pre_scheduler, post_scheduler, pre_lctx, post_lctx,
            pg_ptr, prc_ptr, staging_thrd_ptr, sched_ptr, cpu_id, thread_value, process_node_addr, sched_node_addr),
        !pre_thread.dom().contains(pg_ptr),
        pg_ptr != staging_thrd_ptr,
        ctn_mp.spec_index(ctn_ptr).view_rodata().view().scheduler == sched_ptr,
        !pre_scheduler.spec_index(sched_ptr).shard(cpu_id).queue.dom().contains(sched_node_addr),
        !pre_scheduler.spec_index(sched_ptr).shard(cpu_id).queue.map().dom().contains(sched_node_addr),
        thread_value.state == (ThreadState::SCHEDULED { cpu_id }),
        thread_value.owning_container == ctn_ptr,
        thread_value.scheduler_linkedlist_node.addr() == sched_node_addr,
    ensures
        container_thread_scheduler_wf(ctn_mp, post_thread, post_scheduler),
        forall|t_ptr: RwLockThreadPtr| #![trigger post_thread.dom().contains(t_ptr)] post_thread.dom().contains(t_ptr) ==> ctn_mp.dom().contains(post_thread.spec_index(t_ptr).view().owning_container),
        forall|c_ptr: RwLockContainerPtr| #![trigger ctn_mp.dom().contains(c_ptr)] ctn_mp.dom().contains(c_ptr) ==> post_scheduler.dom().contains(ctn_mp.spec_index(c_ptr).view_rodata().view().scheduler),
{
    reveal(process_subsystem_create_scheduled_thread_eof_transition_framing);
    reveal(container_thread_scheduler_wf);
    reveal(container_thread_wf);
    reveal(container_scheduler_wf);
    seq_push_implies_contains::<RwLockThreadPtr>();
}

pub(super) proof fn process_subsystem_create_scheduled_thread_eof_thread_perms_wf(
    pre_process: ProcessLockedMap, post_process: ProcessLockedMap, pre_thread: ThreadLockedMap,
    post_thread: ThreadLockedMap, pre_scheduler: SchedulerUnLockedMap,
    post_scheduler: SchedulerUnLockedMap, pre_lctx: &LocalContext, post_lctx: &LocalContext,
    pg_ptr: PagePtr, prc_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId, thread_value: Thread, process_node_addr: usize, sched_node_addr: usize,
)
    requires
        thread_perms_wf(pre_thread),
        post_thread.perms_wf(),
        process_subsystem_create_scheduled_thread_eof_transition_framing(pre_process, post_process, pre_thread, post_thread, pre_scheduler, post_scheduler, pre_lctx, post_lctx,
            pg_ptr, prc_ptr, staging_thrd_ptr, sched_ptr, cpu_id, thread_value, process_node_addr, sched_node_addr),
        !pre_thread.dom().contains(pg_ptr),
        pg_ptr != staging_thrd_ptr,
        post_thread.spec_index(pg_ptr).inv(),
        post_thread.spec_index(pg_ptr).locking_thread() is Write,
        post_thread.spec_index(pg_ptr).view().state is SCHEDULED,
        post_thread.spec_index(staging_thrd_ptr).inv(),
        post_thread.spec_index(staging_thrd_ptr).locking_thread() is Write,
    ensures thread_perms_wf(post_thread),
{
    reveal(process_subsystem_create_scheduled_thread_eof_transition_framing);
    reveal(thread_perms_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked);
    reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}
}
