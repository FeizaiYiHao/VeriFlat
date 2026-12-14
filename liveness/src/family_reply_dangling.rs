//! The dangling-caller reply path of `reply` and `reply_and_receive` (design §3.11, family 11): a reply whose caller is a
//! dangling thread of a killed caller takes that thread over (`IpcReplyDanglingCallerTakenOver`,
//! `IpcReplyWakeDanglingCallerTakenOver`), which write-locks the cpu, the running thread, and the dangling thread, now
//! killed; reclaims it and the killed callers it takes over, one killed-thread reclaim step per change within the running
//! thread's container (`IpcReplyDanglingReclaimed`); and releases the cpu and the running thread
//! (`IpcReplyDanglingCallerReleased`). A reclaim step is any of the five killed-thread reclaim steps, so the frame of
//! `reclaim` gives its kill frame.
//!
//! The release pre names only the cpu and its running thread, so a cpu inside always has it enabled
//! (`world_quiescent_behavior_implies_reply_dangling_never_blocked`), as for a held cpu's release (`u_gaps.md`). The trace
//! specification bounds no number of reclaim steps (a chain of killed callers is as long as a call chain other cpus can
//! extend), so the path has no step bound and stays out of `in_world` and `WorldCall`.
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::family_kill::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::reclaim::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_spec::*, syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*};

verus! {
pub open spec fn reply_dangling_label(l: StepLabel) -> bool {
    l is IpcReplyDanglingCallerTakenOver || l is IpcReplyWakeDanglingCallerTakenOver || l is IpcReplyDanglingReclaimed || l is IpcReplyDanglingCallerReleased
}

/// `c` is inside the dangling-caller reply path: its cpu is write-locked and its running thread records the reply.
pub open spec fn in_reply_dangling(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c) && u.cpu_arr[c as int].lock_state is WriteLocked && u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some && cur_thread(u, c).syscall_progress->Some_0 is ReplyDangling
}

/// What a step of the path proves of its cpu `d`: the kill frame of `d`, the thread and process facts, `d`'s mode, no marked
/// process that `d` write-holds, and every page table kept.
pub open spec fn reply_dangling_own_post(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& kill_d_frame(u, u2, d)
    &&& threads_wf(u2) && processes_wf(u2)
    &&& cpu_outside(u2, d) ==> !(u2.cpu_arr[d as int].op is InStep)
    &&& !cpu_outside(u2, d) ==> in_reply_dangling(u2, d) && cur_thread(u2, d).lock_state == (LockStateU::WriteLocked { writer: d })
    &&& op_in_step_kept(u, u2, d)
    &&& cpu_outside(u, d) || in_reply_dangling(u, d)
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed] u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed
        ==> u2.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d })
    &&& tables_kept(u, u2) && u2.prc_mp == u.prc_mp
}

/// The reclaim step of the path is a killed-thread reclaim step of a cpu inside it.
pub proof fn reply_dangling_reclaimed_implies_reclaim_step(u: KernelU, u2: KernelU, d: CpuId)
    requires labeled_step(StepLabel::IpcReplyDanglingReclaimed, u, u2, d),
    ensures
        kernel_u_killed_thread_reclaim_step(u, u2, d), in_reply_dangling(u, d),
        !kernel_u_dangling_thread_reclaimed_refunding_killer_process(u, u2, d), !kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, u2, d),
{
    reveal(kernel_u_killed_thread_reclaim_within_container);
    reveal(ipc_reply_dangling_caller_release_step_pre);
    veriflat_noninterference::ni_ipc::running_thread_not_killing_implies_no_killer_refund(u, u2, d);
}

/// Every step of the path proves what its cpu owes.
pub proof fn reply_dangling_step_implies_own_post(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), reply_dangling_label(l), labeled_step(l, u, u2, d),
    ensures reply_dangling_own_post(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    match l {
        StepLabel::IpcReplyDanglingReclaimed => {
            reply_dangling_reclaimed_implies_reclaim_step(u, u2, d);
            reclaim_step_implies_reclaim_frame(u, u2, d);
            reclaim_frame_implies_kill_d_frame(u, u2, d);
            reclaim_frame_implies_threads_wf(u, u2, d);
            reclaim_frame_implies_processes_wf(u, u2, d);
            assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
            assert(!in_kill(u, d));
            assert(u.thrd_mp[td].state is RUNNING);
            assert(cur_thread(u2, d) == cur_thread(u, d));
        },
        StepLabel::IpcReplyDanglingCallerReleased => {
            reveal(ipc_reply_dangling_caller_release_step_pre); reveal(ipc_reply_dangling_caller_release_step);
            assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
            assert(!in_kill(u, d));
            assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom());
            assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_wf_at(u2.thrd_mp[t]) by {
                if t != td { assert(thread_wf_at(u.thrd_mp[t])); }
            };
            proc_shapes_same_implies_processes_wf(u, u2);
        },
        _ => {
            if l is IpcReplyDanglingCallerTakenOver {
                reveal(ipc_reply_and_receive_take_over_step_pre); reveal(ipc_endpoint_at_entry);
            } else {
                reveal(ipc_reply_wake_take_over_step_pre);
            }
            reveal(ipc_reply_dangling_caller_take_over_step);
            assert(!in_kill(u, d));
            let dp = u.thrd_mp[td].caller->Some_0;
            assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom());
            assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_wf_at(u2.thrd_mp[t]) by {
                if t != td && t != dp { assert(thread_wf_at(u.thrd_mp[t])); }
                if t == dp { assert(thread_wf_at(u.thrd_mp[dp])); }
            };
            proc_shapes_same_implies_processes_wf(u, u2);
        },
    }
}

/// Every step of the path has the kill frame of its cpu.
pub proof fn reply_dangling_step_implies_d_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), reply_dangling_label(l), labeled_step(l, u, u2, d),
    ensures kill_d_frame(u, u2, d),
{
    if l is IpcReplyDanglingReclaimed {
        reply_dangling_reclaimed_implies_reclaim_step(u, u2, d);
        reclaim_step_implies_reclaim_frame(u, u2, d);
        reclaim_frame_implies_kill_d_frame(u, u2, d);
    } else { reply_dangling_step_implies_own_post(u, u2, l, d); }
}

/// Some step of `c` inside the path is enabled: the release step.
pub proof fn in_reply_dangling_implies_release_enabled(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), in_reply_dangling(u, c),
    ensures ipc_reply_dangling_caller_release_step_pre(u, c),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_reply_dangling_caller_release_step_pre);
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
}
} // verus!
