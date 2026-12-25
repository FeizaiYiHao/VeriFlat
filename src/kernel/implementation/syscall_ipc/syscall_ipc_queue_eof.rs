use vstd::prelude::*;
use crate::*;

verus! {
/// Closes `thread_objects_wf` after `ipc_block_thread_on_endpoint`: only the write-held thread entry changed, and with no recorded
/// progress it is no transit thread's partner.
pub(super) proof fn ipc_block_thread_on_endpoint_eof(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).is_init(),
        post.spec_index(thrd_ptr).view().inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).view().sched_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().prc_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().edp_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().trap_frame.addr() == pre.spec_index(thrd_ptr).view().trap_frame.addr(),
        post.spec_index(thrd_ptr).view().fp_area.addr() == pre.spec_index(thrd_ptr).view().fp_area.addr(),
        pre.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !(post.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
        post.spec_index(thrd_ptr).view().syscall_progress.view() is None,
    ensures thread_objects_wf(post),
{
    reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
    reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

/// Closes `endpoint_objects_wf` after `ipc_enqueue_endpoint_waiter`: only the write-held endpoint entry changed.
pub(super) proof fn ipc_enqueue_endpoint_waiter_eof(pre: EndpointLockedMap, post: EndpointLockedMap, edp_ptr: RwLockEndpointPtr)
    requires
        endpoint_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, edp_ptr),
        post.spec_index(edp_ptr).is_init(),
        post.spec_index(edp_ptr).view().inv(),
        post.spec_index(edp_ptr).locking_thread() is Write,
    ensures endpoint_objects_wf(post),
{ reveal(endpoint_objects_wf); }

/// Closes `thread_objects_wf` after `ipc_schedule_endpoint_waiter`: only the write-held waiter entry changed, and a waiter is no transit
/// thread's partner.
pub(super) proof fn ipc_schedule_endpoint_waiter_eof(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).is_init(),
        post.spec_index(thrd_ptr).view().inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).view().sched_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().prc_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().edp_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().trap_frame.addr() == pre.spec_index(thrd_ptr).view().trap_frame.addr(),
        post.spec_index(thrd_ptr).view().fp_area.addr() == pre.spec_index(thrd_ptr).view().fp_area.addr(),
        !(pre.spec_index(thrd_ptr).view().state is RUNNING),
        !(post.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
        post.spec_index(thrd_ptr).view().syscall_progress.view() is None,
    ensures thread_objects_wf(post),
{
    reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
    reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

/// Closes `thread_objects_wf` after `ipc_move_endpoint_waiter_to_transit`: only the write-held waiter entry changed, into unmarked transit
/// with the running thread whose progress names it.
pub(super) proof fn ipc_move_endpoint_waiter_to_transit_eof(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr, current_thrd_ptr: RwLockThreadPtr)
    requires
        thread_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).is_init(),
        post.spec_index(thrd_ptr).view().inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).view().sched_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().prc_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().edp_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().trap_frame.addr() == pre.spec_index(thrd_ptr).view().trap_frame.addr(),
        post.spec_index(thrd_ptr).view().fp_area.addr() == pre.spec_index(thrd_ptr).view().fp_area.addr(),
        current_thrd_ptr != thrd_ptr,
        pre.dom().contains(current_thrd_ptr),
        pre.spec_index(current_thrd_ptr).view().state is RUNNING,
        progress_peer_of(pre.spec_index(current_thrd_ptr).view().syscall_progress.view()) == Some(thrd_ptr),
        !(pre.spec_index(thrd_ptr).view().state is RUNNING),
        post.spec_index(thrd_ptr).view().state is IPC_TRANSIT,
        post.spec_index(thrd_ptr).view().state->IPC_TRANSIT_partner == current_thrd_ptr,
        !post.spec_index(thrd_ptr).being_killed(),
    ensures thread_objects_wf(post),
{
    reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
    reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

/// Closes `thread_objects_wf` after `ipc_schedule_transit_peer`: only the write-held transit entry changed, and a transit thread is no
/// transit thread's partner.
pub(super) proof fn ipc_schedule_transit_peer_eof(pre: ThreadLockedMap, post: ThreadLockedMap, thrd_ptr: RwLockThreadPtr)
    requires
        thread_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, thrd_ptr),
        post.spec_index(thrd_ptr).is_init(),
        post.spec_index(thrd_ptr).view().inv(),
        post.spec_index(thrd_ptr).locking_thread() is Write,
        post.spec_index(thrd_ptr).view().sched_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().sched_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().prc_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().prc_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().edp_linkedlist_node.addr() == pre.spec_index(thrd_ptr).view().edp_linkedlist_node.addr(),
        post.spec_index(thrd_ptr).view().trap_frame.addr() == pre.spec_index(thrd_ptr).view().trap_frame.addr(),
        post.spec_index(thrd_ptr).view().fp_area.addr() == pre.spec_index(thrd_ptr).view().fp_area.addr(),
        pre.spec_index(thrd_ptr).view().state is IPC_TRANSIT,
        !(post.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
        post.spec_index(thrd_ptr).view().syscall_progress.view() is None,
    ensures thread_objects_wf(post),
{
    reveal(thread_objects_wf); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_temp_alloc_empty_unless_wlocked);
    reveal(thread_reserved_pcid_none_unless_wlocked); reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_ipc_transit_wf);
}

/// Closes `endpoint_objects_wf` after `ipc_dequeue_endpoint_waiter`: only the write-held endpoint entry changed.
pub(super) proof fn ipc_dequeue_endpoint_waiter_eof(pre: EndpointLockedMap, post: EndpointLockedMap, edp_ptr: RwLockEndpointPtr)
    requires
        endpoint_objects_wf(pre),
        post.perms_wf(),
        post.unchanged_except(&pre, edp_ptr),
        post.spec_index(edp_ptr).is_init(),
        post.spec_index(edp_ptr).view().inv(),
        post.spec_index(edp_ptr).locking_thread() is Write,
    ensures endpoint_objects_wf(post),
{ reveal(endpoint_objects_wf); }
} // verus!
