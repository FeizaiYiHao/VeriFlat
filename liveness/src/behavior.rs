use vstd::prelude::*;
use crate::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*, syscall_return_quota_spec::*,
    syscall_return_quota_1g_spec::*};
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_hotplug_spec::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;

verus! {
/// The user state at one index of a behaviour, with the label and cpu of the step taken from it.
pub ghost struct Snap { pub u: KernelU, pub label: StepLabel, pub cpu: CpuId }

/// An infinite execution.
pub type Execution<T> = spec_fn(nat) -> T;

/// The labels of the pilot syscalls `new_endpoint`, `mmap_4k`, and `alloc_quota_4k`; the container lock step opens
/// `new_endpoint` and `alloc_quota_4k`, and the release step closes `new_endpoint` and a rejected `alloc_quota_4k`.
pub open spec fn pilot_label(l: StepLabel) -> bool {
    ||| l is ContainerLock || l is ContainerRelease
    ||| l is NewEndpointEnter || l is NewEndpointFinish || l is AllocQuota4k
    ||| l is Mmap4kHold || l is Mmap4kEnter || l is Map4kDirectory || l is Mmap4kDowngrade || l is Mmap4kLeaf || l is Mmap4kExit || l is Mmap4kRelease
}

/// The container lock step and the steps that release the held cpu and container without naming the running thread's
/// lock: the release step, the six container quota moves, and the two child hotplug requests.
pub open spec fn held_step_label(l: StepLabel) -> bool {
    ||| l is ContainerLock || l is ContainerRelease || l is AllocQuota4k || l is AllocQuota2m || l is AllocQuota1g
    ||| l is ReturnQuota4k || l is ReturnQuota2m || l is ReturnQuota1g || l is CpuOfflineRequestChild || l is CpuOnlineChild
    ||| l is NewContainerChildRelease
}

/// The running thread of `d`, if any, records no syscall progress and is not write-held by `d`.
pub open spec fn thread_idle(u: KernelU, d: CpuId) -> bool {
    u.cpu_arr[d as int].current_thrd is Some ==> u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].syscall_progress is None
        && u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].lock_state != (LockStateU::WriteLocked { writer: d })
}

/// The running thread of `d`, if any, records no syscall progress.
pub open spec fn thread_without_progress(u: KernelU, d: CpuId) -> bool {
    u.cpu_arr[d as int].current_thrd is Some ==> u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].syscall_progress is None
}

/// The restriction on the steps of `held_step_label`, a clause U lacks (G43, `u_gaps.md`): the running thread of the acting
/// cpu records no progress. That the cpu does not write-hold that thread is in the steps' own pres (`cpu_thread_not_held`,
/// `held_label_step_implies_thread_not_held`); that the thread records no progress is not, because the kernel's invariants
/// tie a thread's progress only to some write hold of it, not to its own cpu's.
pub open spec fn held_step_allowed(u: KernelU, l: StepLabel, d: CpuId) -> bool { held_step_label(l) ==> thread_without_progress(u, d) }

/// A step of `held_step_label` starts where the acting cpu does not write-hold its running thread: its pre says so.
pub proof fn held_label_step_implies_thread_not_held(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires held_step_label(l), labeled_step(l, u, u2, d),
    ensures cpu_thread_not_held(u, d), index_valid(NUM_CPUS, d),
{
    reveal(container_lock_step_pre); reveal(container_release_step_pre);
    reveal(alloc_quota_4k_step_pre); reveal(alloc_quota_2m_step_pre); reveal(alloc_quota_1g_step_pre);
    reveal(return_quota_4k_step_pre); reveal(return_quota_2m_step_pre); reveal(return_quota_1g_step_pre);
    reveal(cpu_offline_request_child_step_pre); reveal(cpu_online_child_step_pre); reveal(new_container_child_release_step_pre);
}

/// The running thread of a well-formed state is in the thread map, so a held-label step from it starts with that thread idle.
pub proof fn held_step_allowed_implies_thread_idle(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), held_step_label(l), held_step_allowed(u, l, d), labeled_step(l, u, u2, d),
    ensures thread_idle(u, d),
{
    held_label_step_implies_thread_not_held(u, u2, l, d);
    reveal(kernel_u_cpu_ownership_wf);
}

/// `s2` follows `s` by the pilot step `s` records, from a well-formed state.
pub open spec fn pilot_step(s: Snap, s2: Snap) -> bool {
    kernel_u_ownership_wf(s.u) && pilot_label(s.label) && held_step_allowed(s.u, s.label, s.cpu) && labeled_step(s.label, s.u, s2.u, s.cpu)
}

/// Every step of `b` is a pilot step from a well-formed state.
pub open spec fn pilot_behavior(b: Execution<Snap>) -> bool { forall|i: nat| #[trigger] pilot_step(b(i), b(i + 1)) }

/// Weak fairness of cpu `c` as an explicit witness: from every index `i`, `fair(i)` is a later index at which `c` takes a
/// step whose label satisfies `taken`, or at which the step is disabled.
pub open spec fn weakly_fair_witness(b: Execution<Snap>, c: CpuId, enabled: spec_fn(KernelU) -> bool, taken: spec_fn(StepLabel) -> bool, fair: spec_fn(nat) -> nat) -> bool {
    forall|i: nat| #![trigger fair(i)] i <= fair(i) && ((b(fair(i)).cpu == c && taken(b(fair(i)).label)) || !enabled(b(fair(i)).u))
}

/// Every label.
pub open spec fn any_label() -> spec_fn(StepLabel) -> bool { |l: StepLabel| true }

/// The number of steps of `c` at the indices `i..j`.
pub open spec fn own_steps(b: Execution<Snap>, c: CpuId, i: nat, j: nat) -> nat
    decreases j - i,
{
    if j <= i { 0 } else { own_steps(b, c, i, (j - 1) as nat) + if b((j - 1) as nat).cpu == c { 1nat } else { 0nat } }
}

/// `c` takes no step at `i..j`.
pub proof fn no_step_implies_own_steps_zero(b: Execution<Snap>, c: CpuId, i: nat, j: nat)
    requires forall|k: nat| #![trigger b(k)] i <= k < j ==> b(k).cpu != c,
    ensures own_steps(b, c, i, j) == 0,
    decreases j - i,
{ if j > i { no_step_implies_own_steps_zero(b, c, i, (j - 1) as nat); } }

/// Own steps add up over consecutive intervals.
pub proof fn own_steps_split_implies_sum(b: Execution<Snap>, c: CpuId, i: nat, j: nat, k: nat)
    requires i <= j <= k,
    ensures own_steps(b, c, i, k) == own_steps(b, c, i, j) + own_steps(b, c, j, k),
    decreases k - j,
{ if k > j { own_steps_split_implies_sum(b, c, i, j, (k - 1) as nat); } }

/// The first step of `c` at `t..n`, if any.
pub proof fn first_own_step_in(b: Execution<Snap>, c: CpuId, t: nat, n: nat) -> (r: Option<nat>)
    ensures
        r is Some ==> t <= r->Some_0 < n && b(r->Some_0).cpu == c,
        forall|m: nat| #![trigger b(m)] t <= m < n && (r is Some ==> m < r->Some_0) ==> b(m).cpu != c,
    decreases n - t,
{ if t >= n { None } else if b(t).cpu == c { Some(t) } else { first_own_step_in(b, c, t + 1, n) } }

/// `c` takes no step at `i..k`.
pub open spec fn no_own_step(b: Execution<Snap>, c: CpuId, i: nat, k: nat) -> bool { forall|m: nat| #![trigger b(m)] i <= m < k ==> b(m).cpu != c }
} // verus!
