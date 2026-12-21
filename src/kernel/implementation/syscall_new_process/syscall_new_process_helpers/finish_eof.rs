use vstd::prelude::*;
use vstd::assert_seqs_equal;
use crate::*;

verus! {
/// `pre` to `mid` creates the scheduled initial thread; `mid` to `post` releases every lock, clears the staging
/// thread's progress, and attaches the initial endpoint to the new thread.
#[verifier::opaque]
pub(super) open spec fn create_initial_thread_and_finish_new_process_eof_transition_framing(
    pre: KernelK, mid: KernelK, post: KernelK, child_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, uses_fp: bool, endpoint: Option<RwLockEndpointPtr>,
) -> bool {
    &&& kernel_new_thread_fields(&pre, &mid, child_ptr, current_thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, None,
        pre.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view())
    &&& post == (KernelK { it_mp: post.it_mp, prc_mp: post.prc_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, pg_arr: post.pg_arr, sched_mp: post.sched_mp, thrd_mp: post.thrd_mp, edp_mp: post.edp_mp,
        cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ..mid })
    &&& post.pt_mp.dom() == mid.pt_mp.dom()
    &&& kernel_pagetable_nonlock_fields_unchanged(mid.pt_mp, mid.pt_lower.view(), post.pt_mp, post.pt_lower.view())
    &&& forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
        pre.pt_mp.dom().contains(p) && p != pre.prc_mp.spec_index(child_ptr).view().pt_ptr && p != pre.prc_mp.spec_index(pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc).view().pt_ptr
        ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), p).lower.pt_window_locks
    &&& post.it_mp.dom() == mid.it_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)] mid.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).view() == mid.it_mp.spec_index(p).view()
    &&& kernel_cpu_nonlock_fields_unchanged(mid.cpu_arr, post.cpu_arr)
    &&& kernel_process_nonlock_fields_unchanged(mid.prc_mp, post.prc_mp)
    &&& post.sched_mp.dom() == mid.sched_mp.dom()
    &&& forall|s: RwLockSchedulerPtr| #![trigger scheduler_shards_of(post.sched_mp.spec_index(s))]
        mid.sched_mp.dom().contains(s) ==> scheduler_shards_of(post.sched_mp.spec_index(s)) == scheduler_shards_of(mid.sched_mp.spec_index(s))
    &&& post.thrd_mp.dom() == mid.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        mid.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).being_killed() == mid.thrd_mp.spec_index(t).being_killed()
            &&& t != current_thrd_ptr && t != new_thrd_ptr ==> post.thrd_mp.spec_index(t).view() == mid.thrd_mp.spec_index(t).view()
        }
    &&& post.thrd_mp.spec_index(current_thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress, ..mid.thrd_mp.spec_index(current_thrd_ptr).view() })
    &&& post.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view() == (Thread { edp_descriptors: post.thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors, ..mid.thrd_mp.spec_index(new_thrd_ptr).view() })
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view() == if endpoint is Some {
            mid.thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view().update(0, endpoint)
        } else { mid.thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view() }
    &&& post.edp_mp.dom() == mid.edp_mp.dom()
    &&& endpoint is Some ==> post.edp_mp.dom().contains(endpoint->Some_0)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        mid.edp_mp.dom().contains(e) ==> {
            let a = mid.edp_mp.spec_index(e);
            let b = post.edp_mp.spec_index(e);
            &&& b.view().queue.view() == a.view().queue.view()
            &&& b.view().queue_state == a.view().queue_state
            &&& b.view().owning_thrds.view() == if endpoint == Some(e) { a.view().owning_thrds.view().insert((new_thrd_ptr, 0usize)) } else { a.view().owning_thrds.view() }
            &&& b.view().owning_ctn == a.view().owning_ctn
            &&& b.being_killed() == a.being_killed()
        }
}

/// Composes the thread-creation fields with the lock releases, the cleared progress, and the endpoint attachment.
pub(super) proof fn create_initial_thread_and_finish_new_process_eof(
    pre: KernelK, mid: KernelK, post: KernelK, child_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, uses_fp: bool, endpoint: Option<RwLockEndpointPtr>,
)
    requires
        create_initial_thread_and_finish_new_process_eof_transition_framing(pre, mid, post, child_ptr, current_thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, endpoint),
        pre.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc != child_ptr,
    ensures kernel_new_thread_fields(&pre, &post, child_ptr, current_thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, endpoint, None),
{
    reveal(create_initial_thread_and_finish_new_process_eof_transition_framing); reveal(kernel_new_thread_fields);
    reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_process_nonlock_fields_unchanged);
    kernel_pagetable_nonlock_fields_unchanged_transitive(pre.pt_mp, pre.pt_lower.view(), mid.pt_mp, mid.pt_lower.view(), post.pt_mp, post.pt_lower.view());
    assert_seqs_equal!(post.thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view() == Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { endpoint } else { None }), i => {});
}
}
