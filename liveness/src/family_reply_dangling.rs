//! The dead-caller reply path of `reply` and `reply_and_receive` (design §3.11, family 11): a reply whose caller is the dead thread
//! of a killed caller frees it in one step (`IpcReplyDanglingCallerFreed`), which drops the running thread's caller, frees the dead
//! thread and its page, and leaves the cpu and the running thread unlocked. When the cpu's 4K cache has to be drained first, a
//! step before it shows the cpu, the running thread, and the dead caller write-locked (`IpcReplyDanglingCallerLocked`).
//!
//! The free's precondition names only the cpu, its running thread and that thread's dead caller, so a cpu inside the path
//! (after the lock step) always has it enabled (`world_quiescent_behavior_implies_reply_dangling_never_blocked`). The path takes
//! at most two steps.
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
pub open spec fn reply_dangling_label(l: StepLabel) -> bool { l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed }

/// `c` is inside the dead-caller reply path: after the lock step its cpu is in a step, and its cpu, its running thread, and that
/// thread's dead caller are write-locked by `c`.
pub open spec fn in_reply_dangling(u: KernelU, c: CpuId) -> bool {
    let t = cur_thread(u, c);
    &&& index_valid(NUM_CPUS, c) && u.cpu_arr[c as int].lock_state == (LockStateU::WriteLocked { writer: c }) && u.cpu_arr[c as int].current_thrd is Some
    &&& u.cpu_arr[c as int].op is InStep
    &&& ipc_reply_wake_take_over_step_pre(u, c)
    &&& t.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.thrd_mp[t.caller->Some_0].lock_state == (LockStateU::WriteLocked { writer: c })
}

/// What a step of the path proves of its cpu `d`: the kill frame of `d`, the thread and process facts, `d`'s mode, no marked
/// process that `d` write-holds, and every page table kept.
pub open spec fn reply_dangling_own_post(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& kill_d_frame(u, u2, d)
    &&& threads_wf(u2) && processes_wf(u2)
    &&& cpu_outside(u2, d) ==> !(u2.cpu_arr[d as int].op is InStep)
    &&& !cpu_outside(u2, d) ==> in_reply_dangling(u2, d)
    &&& op_in_step_kept(u, u2, d)
    &&& cpu_outside(u, d) || in_reply_dangling(u, d)
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed] u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed
        ==> u2.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d })
    &&& tables_kept(u, u2) && u2.prc_mp == u.prc_mp
}

/// Every step of the path proves what its cpu owes.
pub proof fn reply_dangling_step_implies_own_post(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), reply_dangling_label(l), labeled_step(l, u, u2, d),
    ensures reply_dangling_own_post(u, u2, d), cur_thread(u, d).syscall_progress is None, cur_thread(u2, d).syscall_progress is None,
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_caller_wf); reveal(ipc_reply_wake_take_over_step_pre);
    let td = u.cpu_arr[d as int].current_thrd->Some_0;
    let dp = u.thrd_mp[td].caller->Some_0;
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(!in_kill(u, d));
    if l is IpcReplyDanglingCallerLocked {
        reveal(ipc_reply_dangling_caller_locked_step);
        assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom());
        assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_wf_at(u2.thrd_mp[t]) by {
            assert(thread_wf_at(u.thrd_mp[t]));
        };
        proc_shapes_same_implies_processes_wf(u, u2);
    } else {
        reveal(ipc_reply_dangling_caller_freed_step);
        assert(u2.thrd_mp.dom() =~= u.thrd_mp.dom().remove(dp));
        assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_wf_at(u2.thrd_mp[t]) by {
            assert(thread_wf_at(u.thrd_mp[t]));
        };
        assert forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u2, p)] u2.prc_mp.dom().contains(p) implies proc_wf_at(u2, p) by {
            proc_wf_at_of(u, p);
            let b = u2.prc_mp[p];
            assert forall|t: RwLockThreadPtr| #![trigger b.owned_thrds.contains(t)] b.owned_thrds.contains(t)
                implies !(u2.thrd_mp[t].state is DANGLING) && u2.thrd_mp[t].owning_prc == p by {
                assert(t != dp);
            };
        };
    }
}

/// Every step of the path has the kill frame of its cpu.
pub proof fn reply_dangling_step_implies_d_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), reply_dangling_label(l), labeled_step(l, u, u2, d),
    ensures kill_d_frame(u, u2, d),
{ reply_dangling_step_implies_own_post(u, u2, l, d); }

/// Some step of `c` inside the path is enabled: the free.
pub proof fn in_reply_dangling_implies_free_enabled(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), in_reply_dangling(u, c),
    ensures ipc_reply_wake_take_over_step_pre(u, c),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_reply_wake_take_over_step_pre); reveal(kernel_u_thread_caller_wf);
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
}
} // verus!
