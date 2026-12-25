//! Round 5: the quota moves `alloc_thread_quota_4k`, `alloc_quota_2m`, `alloc_thread_quota_2m`, `alloc_quota_1g`, and
//! `alloc_thread_quota_1g` (`alloc_quota_4k` is a round-1 pilot label), and their inverses `return_quota_{4k,2m,1g}` and
//! `return_thread_quota_{4k,2m,1g}`. A thread quota move is one step from an unlocked cpu, so it has no inside and is never
//! blocked; its call records at most one step. A container quota move (`alloc_quota_*`, `return_quota_*`) records the
//! container lock step first and then its quota step or, rejected, the release step: at most two steps, the second from
//! the held cpu and container (`held_label_step_implies_thread_idle`).
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*, syscall_return_quota_spec::*,
    syscall_return_quota_1g_spec::*};

verus! {
/// The labels of this family.
pub open spec fn alloc_label(l: StepLabel) -> bool {
    ||| l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g
    ||| l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g || l is ReturnThreadQuota1g
}

/// One call of this family with its argument.
pub ghost enum AllocCall {
    ThreadQuota4k { amount: usize }, Quota2m { amount: usize }, ThreadQuota2m { amount: usize }, Quota1g { amount: usize }, ThreadQuota1g { amount: usize },
    ReturnQuota4k { amount: usize }, ReturnThreadQuota4k { amount: usize }, ReturnQuota2m { amount: usize }, ReturnThreadQuota2m { amount: usize },
    ReturnQuota1g { amount: usize }, ReturnThreadQuota1g { amount: usize },
}

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it: nothing, the success step of a thread quota
/// move, or the container lock step and the quota or release step of a container quota move.
pub open spec fn alloc_call_trace_ok(call: AllocCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    t.len() == 0 || match call {
        AllocCall::ThreadQuota4k { amount } => alloc_thread_quota_4k_syscall_trace(t, t[0].old_u, t[0].new_u, c, amount, RetValueType::Success),
        AllocCall::Quota2m { amount } => exists|ret: RetValueType| #[trigger] alloc_quota_2m_syscall_trace(t, t[0].old_u, t.last().new_u, c, amount, ret),
        AllocCall::ThreadQuota2m { amount } => alloc_thread_quota_2m_syscall_trace(t, t[0].old_u, t[0].new_u, c, amount, RetValueType::Success),
        AllocCall::Quota1g { amount } => exists|ret: RetValueType| #[trigger] alloc_quota_1g_syscall_trace(t, t[0].old_u, t.last().new_u, c, amount, ret),
        AllocCall::ThreadQuota1g { amount } => alloc_thread_quota_1g_syscall_trace(t, t[0].old_u, t[0].new_u, c, amount, RetValueType::Success),
        AllocCall::ReturnQuota4k { amount } => exists|ret: RetValueType| #[trigger] return_quota_4k_syscall_trace(t, t[0].old_u, t.last().new_u, c, amount, ret),
        AllocCall::ReturnThreadQuota4k { amount } => return_thread_quota_4k_syscall_trace(t, t[0].old_u, t[0].new_u, c, amount, RetValueType::Success),
        AllocCall::ReturnQuota2m { amount } => exists|ret: RetValueType| #[trigger] return_quota_2m_syscall_trace(t, t[0].old_u, t.last().new_u, c, amount, ret),
        AllocCall::ReturnThreadQuota2m { amount } => return_thread_quota_2m_syscall_trace(t, t[0].old_u, t[0].new_u, c, amount, RetValueType::Success),
        AllocCall::ReturnQuota1g { amount } => exists|ret: RetValueType| #[trigger] return_quota_1g_syscall_trace(t, t[0].old_u, t.last().new_u, c, amount, ret),
        AllocCall::ReturnThreadQuota1g { amount } => return_thread_quota_1g_syscall_trace(t, t[0].old_u, t[0].new_u, c, amount, RetValueType::Success),
    }
}

pub open spec fn alloc_call_bound(call: AllocCall) -> nat {
    match call {
        AllocCall::Quota2m { .. } | AllocCall::Quota1g { .. } | AllocCall::ReturnQuota4k { .. } | AllocCall::ReturnQuota2m { .. } | AllocCall::ReturnQuota1g { .. } => 2,
        _ => 1,
    }
}

/// Every complete trace of a quota move has at most one step, or two for a container quota move.
pub proof fn alloc_call_trace_ok_implies_len_bounded(call: AllocCall, t: Seq<KernelStep>, c: CpuId)
    requires alloc_call_trace_ok(call, t, c),
    ensures t.len() <= alloc_call_bound(call),
{
    reveal(alloc_thread_quota_4k_syscall_trace); reveal(alloc_quota_2m_syscall_trace); reveal(alloc_thread_quota_2m_syscall_trace);
    reveal(alloc_quota_1g_syscall_trace); reveal(alloc_thread_quota_1g_syscall_trace);
    reveal(return_quota_4k_syscall_trace); reveal(return_thread_quota_4k_syscall_trace); reveal(return_quota_2m_syscall_trace);
    reveal(return_thread_quota_2m_syscall_trace); reveal(return_quota_1g_syscall_trace); reveal(return_thread_quota_1g_syscall_trace);
}

/// A quota step of `d` keeps every other cpu, every pagetable, and every lock but, for a container quota move, those of `d`
/// and its container, which it releases; `d` is unlocked after.
pub proof fn alloc_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), alloc_label(l), labeled_step(l, u, u2, d),
    ensures single_step_frame(u, u2, d),
{
    if held_step_label(l) { held_label_step_implies_thread_idle(u, u2, l, d); }
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::AllocThreadQuota4k { alloc_amount } => { reveal(alloc_thread_quota_4k_step_pre); reveal(kernel_u_process2thread_quota_4k_moved); },
        StepLabel::AllocQuota2m { alloc_amount } => { reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved); },
        StepLabel::AllocThreadQuota2m { alloc_amount } => { reveal(alloc_thread_quota_2m_step_pre); reveal(kernel_u_process2thread_quota_2m_moved); },
        StepLabel::AllocQuota1g { alloc_amount } => { reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved); },
        StepLabel::AllocThreadQuota1g { alloc_amount } => { reveal(alloc_thread_quota_1g_step_pre); reveal(kernel_u_process2thread_quota_1g_moved); },
        StepLabel::ReturnQuota4k { return_amount } => { reveal(return_quota_4k_step_pre); reveal(kernel_u_process2container_quota_4k_moved); },
        StepLabel::ReturnThreadQuota4k { return_amount } => { reveal(return_thread_quota_4k_step_pre); reveal(kernel_u_thread2process_quota_4k_moved); },
        StepLabel::ReturnQuota2m { return_amount } => { reveal(return_quota_2m_step_pre); reveal(kernel_u_process2container_quota_2m_moved); },
        StepLabel::ReturnThreadQuota2m { return_amount } => { reveal(return_thread_quota_2m_step_pre); reveal(kernel_u_thread2process_quota_2m_moved); },
        StepLabel::ReturnQuota1g { return_amount } => { reveal(return_quota_1g_step_pre); reveal(kernel_u_process2container_quota_1g_moved); },
        StepLabel::ReturnThreadQuota1g { return_amount } => { reveal(return_thread_quota_1g_step_pre); reveal(kernel_u_thread2process_quota_1g_moved); },
        _ => {},
    }
    let ud = u.cpu_arr[d as int];
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && ux.current_thrd == ud.current_thrd { assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x })); }
    };
}
} // verus!
