use vstd::prelude::*;
use crate::*;
use super::syscall_thread_exit_spec::*;
use super::syscall_thread_exit_trace::*;
use super::syscall_thread_exit_drop::thread_exit_drop_descriptors;
use super::syscall_thread_exit_reclaim::thread_exit_reclaim;
use super::syscall_thread_exit_finish::thread_exit_finish;
use super::syscall_thread_exit_entry::{thread_exit_lock_entry, ThreadExitEntered};

verus! {
/// Exit the running thread. Success records, for its container's root process (of depth 0), the container lock step that
/// write-locks the cpu and the container; an entering step that write-locks the cpu, the process, and the thread, and wakes the
/// caller the thread serves with `callee_exited_result` of its state (EndThread for a caller blocked by the page-fault entry, else
/// ErrorIpcCalleeExited) or frees the dead thread of a killed caller, after a step that shows these locks and the dead caller's
/// when freeing it drains the cpu's 4K cache first; one step per descriptor holding an endpoint; for the process's last thread,
/// the reclaiming steps that write-lock the process's page table, hide its user L4 entries one at a time, flush its PCID once,
/// give up the process's PCI functions, empty its IOMMU table, refund the freed pages' quota, and return the thread's and the
/// process's quota to their container; and a finishing step that removes the thread, returns its page and quotas, makes an
/// emptied process a zombie that releases its PCID, leaves the cpu idle, and unlocks the process and the cpu, or for the root
/// process keeps the cpu and the container for the container release step, which unlocks the container first. A refused exit
/// makes the thread a zombie in one step, or records no step when its killer has already marked it; a cpu no longer Running or
/// marked by a killer records no step. The result is `thread_exit_syscall_result` of the state at entry.
pub fn syscall_thread_exit(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        thread_exit_syscall_spec(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)),
            final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id, ret, thread_exit_step_bound()),
{
    let entry = match thread_exit_lock_entry(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id) { Ok(entry) => entry, Err(ret) => return ret };
    let ThreadExitEntered { ctn_ptr, prc_ptr, thrd_ptr, root, cpu_lock_perm, ctn_lock_perm: container_lock_perm, prc_lock_perm: process_lock_perm, thrd_lock_perm: thread_lock_perm } = entry;
    let Tracked(cpu_lock_perm) = cpu_lock_perm;
    let Tracked(container_lock_perm) = container_lock_perm;
    let Tracked(process_lock_perm) = process_lock_perm;
    let Tracked(thread_lock_perm) = thread_lock_perm;
    let ghost n = old(steps).view().len() as int;
    let ghost start = if root { n + 1 } else { n };
    let ghost pre = if root { steps.view()[n + 1].old_u } else { kernel_k_to_kernel_u(*old(krnl)) };
    let ghost entered_steps = steps.view();
    proof {
        assert(krnl.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
        container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr);
    }
    thread_exit_drop_descriptors(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, Tracked(&thread_lock_perm), Ghost(start), Ghost(pre), Ghost(root));
    proof { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); process_objects_wf_at(krnl.prc_mp, prc_ptr); krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.wf_implies_view_len_eq_len(); }
    let last = krnl.prc_mp.borrow_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(&process_lock_perm)).owned_thrds.len() == 1;
    if last {
        thread_exit_reclaim(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, Tracked(&cpu_lock_perm), Tracked(&process_lock_perm),
            Tracked(&thread_lock_perm), Ghost(start), Ghost(pre), Ghost(root));
    }
    proof { assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }; }
    thread_exit_finish(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, last, Tracked(cpu_lock_perm), Tracked(container_lock_perm),
        Tracked(process_lock_perm), Tracked(thread_lock_perm), Ghost(start), Ghost(pre),
        Ghost(if root { (thread_exit_step_bound() - 1) as nat } else { thread_exit_step_bound() }), root);
    proof {
        no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx);
        let trace = steps.view().subrange(n, steps.view().len() as int);
        kernel_cpu_projection_at(old(krnl), cpu_id); kernel_process_projection_at(old(krnl), prc_ptr);
        if root {
            assert(kernel_steps_prefix_unchanged(entered_steps, entered_steps)) by { reveal(kernel_steps_prefix_unchanged); };
            kernel_steps_prefix_unchanged_index(entered_steps, steps.view(), n);
            assert(trace.subrange(1, trace.len() as int) =~= steps.view().subrange(start, steps.view().len() as int));
        }
        thread_exit_trace_from_entered(trace, kernel_k_to_kernel_u(*old(krnl)), pre, kernel_k_to_kernel_u(*krnl), cpu_id, root, thread_exit_step_bound());
    }
    RetValueType::CpuIdle
}
} // verus!
