use vstd::prelude::*;
use crate::*;

verus! {
pub open spec fn thread_process_management_fields_unchanged(pre: ThreadLockedMap, post: ThreadLockedMap) -> bool {
    &&& pre.dom() =~= post.dom()
    &&& forall|t_ptr: RwLockThreadPtr|
        #![trigger pre.spec_index(t_ptr)]
        #![trigger post.spec_index(t_ptr)]
        pre.dom().contains(t_ptr) ==> {
            &&& post.spec_index(t_ptr).view().state == pre.spec_index(t_ptr).view().state
            &&& post.spec_index(t_ptr).view().caller == pre.spec_index(t_ptr).view().caller
            &&& post.spec_index(t_ptr).view().callee == pre.spec_index(t_ptr).view().callee
            &&& post.spec_index(t_ptr).view().call_depth == pre.spec_index(t_ptr).view().call_depth
            &&& post.spec_index(t_ptr).view().owning_ctn == pre.spec_index(t_ptr).view().owning_ctn
            &&& post.spec_index(t_ptr).view().ctn_depth == pre.spec_index(t_ptr).view().ctn_depth
            &&& post.spec_index(t_ptr).view().sched_linkedlist_node.addr() == pre.spec_index(t_ptr).view().sched_linkedlist_node.addr()
            &&& post.spec_index(t_ptr).view().owning_prc == pre.spec_index(t_ptr).view().owning_prc
            &&& post.spec_index(t_ptr).view().prc_depth == pre.spec_index(t_ptr).view().prc_depth
            &&& post.spec_index(t_ptr).view().prc_pt_ptr == pre.spec_index(t_ptr).view().prc_pt_ptr
            &&& post.spec_index(t_ptr).view().prc_linkedlist_node.addr() == pre.spec_index(t_ptr).view().prc_linkedlist_node.addr()
            &&& post.spec_index(t_ptr).view().prc_linkedlist_node.is_init() == pre.spec_index(t_ptr).view().prc_linkedlist_node.is_init()
            &&& post.spec_index(t_ptr).view().edp_descriptors == pre.spec_index(t_ptr).view().edp_descriptors
            &&& post.spec_index(t_ptr).view().blocking_edp_ptr == pre.spec_index(t_ptr).view().blocking_edp_ptr
            &&& post.spec_index(t_ptr).view().edp_linkedlist_node.addr() == pre.spec_index(t_ptr).view().edp_linkedlist_node.addr()
            &&& post.spec_index(t_ptr).view().upper_ctn_seq == pre.spec_index(t_ptr).view().upper_ctn_seq
            &&& post.spec_index(t_ptr).view().uses_fp == pre.spec_index(t_ptr).view().uses_fp
        }
}

pub proof fn thread_invariant_fields_unchanged_implies_process_management_fields(pre: ThreadLockedMap, post: ThreadLockedMap)
    requires
        thread_invariant_fields_unchanged(pre, post),
    ensures
        thread_process_management_fields_unchanged(pre, post),
{
}

pub proof fn thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre: ThreadLockedMap, post: ThreadLockedMap)
    requires
        thread_caller_callee_wf(pre),
        thread_process_management_fields_unchanged(pre, post),
    ensures
        thread_caller_callee_wf(post),
{ reveal(thread_caller_callee_wf); }

pub proof fn thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre: ThreadLockedMap, post: ThreadLockedMap, endpoint_map: EndpointLockedMap)
    requires
        thread_endpoint_descriptors_wf(pre, endpoint_map),
        thread_process_management_fields_unchanged(pre, post),
    ensures
        thread_endpoint_descriptors_wf(post, endpoint_map),
{ thread_endpoint_descriptors_wf_preserved_for_descriptor_eq(pre, post, endpoint_map, endpoint_map); }

pub proof fn thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre: ThreadLockedMap, post: ThreadLockedMap, endpoint_map: EndpointLockedMap)
    requires
        thread_endpoint_queue_wf(pre, endpoint_map),
        thread_process_management_fields_unchanged(pre, post),
    ensures
        thread_endpoint_queue_wf(post, endpoint_map),
{ reveal(thread_endpoint_queue_wf); }

pub proof fn container_thread_endpoint_wf_preserved_for_thread_process_management_fields(container_map: ContainerLockedMap, pre: ThreadLockedMap, post: ThreadLockedMap, endpoint_map: EndpointLockedMap)
    requires
        container_thread_endpoint_wf(container_map, pre, endpoint_map),
        thread_process_management_fields_unchanged(pre, post),
    ensures
        container_thread_endpoint_wf(container_map, post, endpoint_map),
{ reveal(container_thread_endpoint_wf); }

pub proof fn thread_scheduler_wf_preserved_for_thread_process_management_fields(container_map: ContainerLockedMap, pre: ThreadLockedMap, post: ThreadLockedMap, scheduler_map: SchedulerUnLockedMap)
    requires
        thread_scheduler_wf(container_map, pre, scheduler_map),
        thread_process_management_fields_unchanged(pre, post),
    ensures
        thread_scheduler_wf(container_map, post, scheduler_map),
{ reveal(thread_scheduler_wf); }

pub proof fn container_thread_wf_preserved_for_thread_process_management_fields(container_map: ContainerLockedMap, pre: ThreadLockedMap, post: ThreadLockedMap)
    requires
        container_thread_wf(container_map, pre),
        thread_process_management_fields_unchanged(pre, post),
    ensures
        container_thread_wf(container_map, post),
{ reveal(container_thread_wf); }

pub proof fn process_thread_wf_preserved_for_thread_process_management_fields(process_map: ProcessLockedMap, pre: ThreadLockedMap, post: ThreadLockedMap)
    requires
        process_thread_wf(process_map, pre),
        thread_process_management_fields_unchanged(pre, post),
        forall|t_ptr: RwLockThreadPtr| #![trigger post.spec_index(t_ptr).being_killed()]
            pre.dom().contains(t_ptr) && post.spec_index(t_ptr).being_killed() ==> pre.spec_index(t_ptr).being_killed() && post.spec_index(t_ptr).locking_thread() == pre.spec_index(t_ptr).locking_thread(),
        forall|t_ptr: RwLockThreadPtr| #![trigger post.spec_index(t_ptr)] pre.dom().contains(t_ptr) && pre.spec_index(t_ptr).being_killed() ==> post.spec_index(t_ptr).being_killed(),
    ensures
        process_thread_wf(process_map, post),
{ reveal(process_thread_wf); }

pub proof fn thread_cpu_wf_preserved_for_thread_process_management_fields(pre: ThreadLockedMap, post: ThreadLockedMap, cpu_array: CpuLockedArray)
    requires
        thread_cpu_wf(pre, cpu_array),
        thread_process_management_fields_unchanged(pre, post),
        forall|t_ptr: RwLockThreadPtr| #![trigger post.spec_index(t_ptr).killer_info()]
            pre.dom().contains(t_ptr) && pre.spec_index(t_ptr).view().state is RUNNING && pre.spec_index(t_ptr).being_killed()
                ==> post.spec_index(t_ptr).killer_info() == pre.spec_index(t_ptr).killer_info() && post.spec_index(t_ptr).locking_thread() == pre.spec_index(t_ptr).locking_thread(),
    ensures
        thread_cpu_wf(post, cpu_array),
{ reveal(thread_cpu_wf); }
}
