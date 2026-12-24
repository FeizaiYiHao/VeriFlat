//! Route I, IronFleet style: no temporal operators. Lemmas take the behaviour and an index and return the later index as
//! their result; weak fairness is an explicit witness function (`weakly_fair_witness`). This file uses no `exists` and
//! no `choose`.
use vstd::prelude::*;
use crate::*;
use veriflat_syscall_new_thread::syscall_new_endpoint::syscall_new_endpoint_spec::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::syscall_alloc_quota_spec::*;

verus! {
/// Some step of `c` is enabled at every index from `i` at which `c` is inside a pilot syscall.
pub open spec fn pilot_never_blocked_from(b: Execution<Snap>, c: CpuId, i: nat) -> bool {
    forall|k: nat| #![trigger b(k)] i <= k && in_pilot(b(k).u, c) ==> pilot_next_pre(b(k).u, c)
}

/// Theorem (a), counting part: while `c` stays inside a pilot syscall from `i` to `j`, its own steps there plus its
/// measure at `j` do not exceed its measure at `i`. So `c` leaves within `pilot_measure(b(i).u, c) + 1` own steps, with no
/// fairness or enabledness hypothesis.
pub proof fn pilot_behavior_implies_own_steps_bounded_by_measure(b: Execution<Snap>, c: CpuId, i: nat, j: nat)
    requires pilot_behavior(b), i <= j, forall|k: nat| #![trigger b(k)] i <= k <= j ==> in_pilot(b(k).u, c),
    ensures own_steps(b, c, i, j) + pilot_measure(b(j).u, c) <= pilot_measure(b(i).u, c),
    decreases j - i,
{
    if j > i {
        let k = (j - 1) as nat;
        pilot_behavior_implies_own_steps_bounded_by_measure(b, c, i, k);
        assert(pilot_step(b(k), b(k + 1)) && in_pilot(b(k).u, c) && in_pilot(b(j).u, c));
        if b(k).cpu == c { pilot_own_step_implies_measure_decreases(b(k).u, b(j).u, b(k).label, c); }
        else { pilot_other_step_implies_cpu_slice_unchanged(b(k).u, b(j).u, b(k).label, b(k).cpu, c); }
    }
}

/// From `t`, while `c` has not stepped since `i` and its slice is the one at `i`, weak fairness finds the first own step
/// `s` of `c` at or after `t`; the slice of `c` is still the one at `i` there.
proof fn fair_enabled_slice_implies_first_own_step(b: Execution<Snap>, c: CpuId, fair: spec_fn(nat) -> nat, i: nat, t: nat) -> (s: nat)
    requires
        pilot_behavior(b), index_valid(NUM_CPUS, c), in_pilot(b(i).u, c), i <= t <= fair(i),
        weakly_fair_witness(b, c, pilot_enabled(c), any_label(), fair),
        forall|k: nat| #![trigger b(k)] i <= k && cpu_slice(b(k).u, c) == cpu_slice(b(i).u, c) ==> pilot_next_pre(b(k).u, c),
        forall|k: nat| #![trigger b(k)] i <= k < t ==> b(k).cpu != c,
        cpu_slice(b(t).u, c) == cpu_slice(b(i).u, c),
    ensures
        t <= s <= fair(i), b(s).cpu == c, cpu_slice(b(s).u, c) == cpu_slice(b(i).u, c), in_pilot(b(s).u, c),
        forall|k: nat| #![trigger b(k)] i <= k < s ==> b(k).cpu != c,
    decreases fair(i) - t,
{
    assert(in_pilot(b(t).u, c));
    if b(t).cpu == c { t }
    else {
        assert(fair(i) == fair(i));
        assert(t < fair(i)) by { if t == fair(i) { assert(pilot_next_pre(b(t).u, c)); } };
        assert(pilot_step(b(t), b(t + 1)));
        pilot_other_step_implies_cpu_slice_unchanged(b(t).u, b(t + 1).u, b(t).label, b(t).cpu, c);
        fair_enabled_slice_implies_first_own_step(b, c, fair, i, t + 1)
    }
}

/// Theorem (a): a cpu `c` inside a pilot syscall at `i` that is never blocked from `i` and is weakly fair leaves the
/// syscall: it takes its last step inside at the returned `s`, after at most `pilot_measure(b(i).u, c) + 1` own steps.
pub proof fn pilot_cpu_never_blocked_and_fair_implies_leaves(b: Execution<Snap>, c: CpuId, fair: spec_fn(nat) -> nat, i: nat) -> (s: nat)
    requires
        pilot_behavior(b), in_pilot(b(i).u, c), pilot_never_blocked_from(b, c, i),
        weakly_fair_witness(b, c, pilot_enabled(c), any_label(), fair),
    ensures i <= s, b(s).cpu == c, in_pilot(b(s).u, c), !in_pilot(b(s + 1).u, c), own_steps(b, c, i, s + 1) <= pilot_measure(b(i).u, c) + 1,
    decreases pilot_measure(b(i).u, c),
{
    assert forall|k: nat| #![trigger b(k)] i <= k && cpu_slice(b(k).u, c) == cpu_slice(b(i).u, c) implies pilot_next_pre(b(k).u, c) by { assert(in_pilot(b(k).u, c)); };
    let s0 = fair_enabled_slice_implies_first_own_step(b, c, fair, i, i);
    no_step_implies_own_steps_zero(b, c, i, s0);
    assert(pilot_step(b(s0), b(s0 + 1)));
    pilot_own_step_implies_measure_decreases(b(s0).u, b(s0 + 1).u, b(s0).label, c);
    if !in_pilot(b(s0 + 1).u, c) { s0 }
    else {
        let s = pilot_cpu_never_blocked_and_fair_implies_leaves(b, c, fair, s0 + 1);
        own_steps_split_implies_sum(b, c, i, s0 + 1, s + 1);
        s
    }
}

/// Theorem (c), lock invariant: `new_endpoint_locks_held` at `i` holds at every later index.
pub proof fn pilot_behavior_implies_new_endpoint_locks_held_kept(b: Execution<Snap>, i: nat, k: nat)
    requires pilot_behavior(b), i <= k, new_endpoint_locks_held(b(i).u),
    ensures new_endpoint_locks_held(b(k).u),
    decreases k - i,
{
    if k > i {
        let j = (k - 1) as nat;
        pilot_behavior_implies_new_endpoint_locks_held_kept(b, i, j);
        assert(pilot_step(b(j), b(j + 1)));
        pilot_step_implies_new_endpoint_locks_held(b(j).u, b(k).u, b(j).label, b(j).cpu);
    }
}

/// Theorem (c), owner invariant: `container_owner_held` of `ctn` at `i` holds at every later index.
pub proof fn pilot_behavior_implies_container_owner_held_kept(b: Execution<Snap>, ctn: RwLockContainerPtr, i: nat, k: nat)
    requires pilot_behavior(b), i <= k, container_owner_held(b(i).u, ctn),
    ensures container_owner_held(b(k).u, ctn),
    decreases k - i,
{
    if k > i {
        let j = (k - 1) as nat;
        pilot_behavior_implies_container_owner_held_kept(b, ctn, i, j);
        assert(pilot_step(b(j), b(j + 1)));
        pilot_step_implies_container_owner_held(b(j).u, b(k).u, b(j).label, b(j).cpu, ctn);
    }
}

/// Theorem (c), no deadlock in endpoint creation: with `new_endpoint_locks_held` at `i`, a cpu inside endpoint creation
/// at any later index can take its finish step, so it never waits.
pub proof fn new_endpoint_locks_held_implies_never_blocked(b: Execution<Snap>, i: nat, k: nat, x: CpuId)
    requires pilot_behavior(b), i <= k, new_endpoint_locks_held(b(i).u), in_new_endpoint(b(k).u, x),
    ensures new_endpoint_exit_step_pre(b(k).u, x),
{
    pilot_behavior_implies_new_endpoint_locks_held_kept(b, i, k);
    assert(pilot_step(b(k), b(k + 1)));
    new_endpoint_locks_held_implies_finish_enabled(b(k).u, x);
}

/// From `t`, while `h` has not stepped since `i` and holds its container `ctn`, weak fairness finds the first own step `s`
/// of `h` at or after `t`; `h` still holds `ctn` there, with the measure it had at `i`.
proof fn fair_container_holder_implies_first_own_step(b: Execution<Snap>, h: CpuId, ctn: RwLockContainerPtr, fair: spec_fn(nat) -> nat, i: nat, t: nat) -> (s: nat)
    requires
        pilot_behavior(b), new_endpoint_locks_held(b(i).u), i <= t <= fair(i), weakly_fair_witness(b, h, pilot_enabled(h), any_label(), fair),
        forall|k: nat| #![trigger b(k)] i <= k < t ==> b(k).cpu != h && container_holder(b(k).u, h, ctn),
        container_holder(b(t).u, h, ctn), pilot_measure(b(t).u, h) == pilot_measure(b(i).u, h),
    ensures
        t <= s <= fair(i), b(s).cpu == h, pilot_measure(b(s).u, h) == pilot_measure(b(i).u, h),
        forall|k: nat| #![trigger b(k)] i <= k < s ==> b(k).cpu != h,
        forall|k: nat| #![trigger b(k)] i <= k <= s ==> container_holder(b(k).u, h, ctn),
    decreases fair(i) - t,
{
    if b(t).cpu == h { t }
    else {
        assert(fair(i) == fair(i));
        assert(pilot_step(b(t), b(t + 1)));
        pilot_behavior_implies_new_endpoint_locks_held_kept(b, i, t);
        container_holder_implies_step_enabled(b(t).u, h, ctn);
        pilot_other_step_implies_container_holder_kept(b(t).u, b(t + 1).u, b(t).label, b(t).cpu, h, ctn);
        fair_container_holder_implies_first_own_step(b, h, ctn, fair, i, t + 1)
    }
}

/// Theorem (b), release: a weakly fair cpu `h` that holds its container `ctn` at `i`, under `new_endpoint_locks_held`,
/// takes its release or quota step at the returned `s`, holds `ctn` up to `s`, and leaves it unlocked without owner at
/// `s + 1`.
pub proof fn container_holder_fair_implies_container_released(b: Execution<Snap>, h: CpuId, ctn: RwLockContainerPtr, fair: spec_fn(nat) -> nat, i: nat) -> (s: nat)
    requires
        pilot_behavior(b), new_endpoint_locks_held(b(i).u), container_holder(b(i).u, h, ctn), weakly_fair_witness(b, h, pilot_enabled(h), any_label(), fair),
    ensures
        i <= s, b(s).cpu == h, b(s).label is ContainerRelease || b(s).label is AllocQuota4k, container_unlocked(b(s + 1).u, ctn),
        forall|k: nat| #![trigger b(k)] i <= k <= s ==> container_holder(b(k).u, h, ctn),
    decreases pilot_measure(b(i).u, h),
{
    let s0 = fair_container_holder_implies_first_own_step(b, h, ctn, fair, i, i);
    assert(pilot_step(b(s0), b(s0 + 1)));
    pilot_own_step_implies_container_released_or_holder_kept(b(s0).u, b(s0 + 1).u, b(s0).label, h, ctn);
    if container_unlocked(b(s0 + 1).u, ctn) { s0 }
    else {
        pilot_behavior_implies_new_endpoint_locks_held_kept(b, i, s0 + 1);
        container_holder_fair_implies_container_released(b, h, ctn, fair, s0 + 1)
    }
}

/// From `t`, container `ctn`, unlocked at `t` and kept unlocked by every step but the container lock step of `w`, stays
/// unlocked up to `k` while `w` does not step.
proof fn unlocked_container_kept_while_waiter_idle(b: Execution<Snap>, w: CpuId, ctn: RwLockContainerPtr, i: nat, t: nat, k: nat)
    requires
        i <= t <= k, container_unlocked(b(t).u, ctn), forall|m: nat| #![trigger b(m)] t <= m < k ==> b(m).cpu != w,
        forall|k: nat| #![trigger b(k)] i <= k && container_unlocked(b(k).u, ctn) && !(b(k).cpu == w && b(k).label is ContainerLock)
            ==> container_unlocked(b(k + 1).u, ctn),
    ensures container_unlocked(b(k).u, ctn),
    decreases k - t,
{
    if k > t {
        let p = (k - 1) as nat;
        unlocked_container_kept_while_waiter_idle(b, w, ctn, i, t, p);
        assert(b(p).cpu != w);
    }
}

/// Theorem (b), waiter: cpu `w` wants to write-lock container `ctn`, which cpu `h` holds at `i`. If `h` is weakly fair, no
/// other step relocks `ctn` once it is free, `w`'s container lock step is enabled whenever `ctn` is unlocked before `w`'s
/// first step since `i`, that first step is the container lock step, and `w` is weakly fair for it, then `w` locks at the
/// returned index, its first step since `i`.
pub proof fn container_holder_and_fair_waiter_implies_container_locked(b: Execution<Snap>, h: CpuId, w: CpuId, ctn: RwLockContainerPtr, fair_h: spec_fn(nat) -> nat,
    fair_w: spec_fn(nat) -> nat, i: nat) -> (k: nat)
    requires
        pilot_behavior(b), new_endpoint_locks_held(b(i).u), container_holder(b(i).u, h, ctn),
        weakly_fair_witness(b, h, pilot_enabled(h), any_label(), fair_h),
        weakly_fair_witness(b, w, lock_enabled(w), lock_taken(), fair_w),
        forall|k: nat| #![trigger b(k)] i <= k && no_own_step(b, w, i, k) && container_unlocked(b(k).u, ctn) ==> container_lock_step_pre(b(k).u, w),
        forall|k: nat| #![trigger b(k)] i <= k && no_own_step(b, w, i, k) && b(k).cpu == w ==> b(k).label is ContainerLock,
        forall|k: nat| #![trigger b(k)]
            i <= k && container_unlocked(b(k).u, ctn) && !(b(k).cpu == w && b(k).label is ContainerLock) ==> container_unlocked(b(k + 1).u, ctn),
    ensures i <= k, b(k).cpu == w, b(k).label is ContainerLock, own_steps(b, w, i, k) == 0,
{
    let s = container_holder_fair_implies_container_released(b, h, ctn, fair_h, i);
    assert(fair_w(s + 1) == fair_w(s + 1));
    let n = fair_w(s + 1);
    let k = match first_own_step_in(b, w, i, n) {
        Some(f) => f,
        None => {
            unlocked_container_kept_while_waiter_idle(b, w, ctn, i, s + 1, n);
            assert(no_own_step(b, w, i, n));
            assert(container_lock_step_pre(b(n).u, w));
            n
        },
    };
    assert(no_own_step(b, w, i, k));
    no_step_implies_own_steps_zero(b, w, i, k);
    k
}

/// From `j` on, without a conflict at `j` and with no container lock step of a process shallower than `depth` in `ctn`,
/// no index has a lock-order conflict.
proof fn no_shallower_locker_implies_no_conflict_from(b: Execution<Snap>, ctn: RwLockContainerPtr, depth: usize, j: nat, k: nat)
    requires
        pilot_behavior(b), j <= k, !lock_order_conflict(b(j).u, ctn, depth),
        forall|k: nat| #![trigger b(k)] j <= k && b(k).label is ContainerLock && b(k).u.cpu_arr[b(k).cpu as int].owning_ctn == ctn
            ==> b(k).u.prc_mp[b(k).u.cpu_arr[b(k).cpu as int].current_prc->Some_0].depth >= depth,
    ensures !lock_order_conflict(b(k).u, ctn, depth),
    decreases k - j,
{
    if k > j {
        let p = (k - 1) as nat;
        no_shallower_locker_implies_no_conflict_from(b, ctn, depth, j, p);
        assert(pilot_step(b(p), b(p + 1)));
        pilot_step_implies_no_lock_order_conflict_kept(b(p).u, b(k).u, b(p).label, b(p).cpu, ctn, depth);
    }
}

/// Theorem (c), retry after `ErrorContainerLockOrderConflict`: with the lock invariants at `i`, every cpu weakly fair,
/// and no container lock step of a process shallower than `depth` in `ctn` from `i` on, there is an index `j` from which
/// `ctn` never has a lock-order conflict for `depth`, so a retry of a process at that depth in `ctn` started at any index
/// from `j` does not return `ErrorContainerLockOrderConflict`
/// (`no_lock_order_conflict_implies_alloc_quota_4k_result_not_conflict`).
pub proof fn no_shallower_entrant_and_fairness_implies_lock_order_conflict_ends(b: Execution<Snap>, ctn: RwLockContainerPtr, depth: usize,
    fair: spec_fn(CpuId) -> spec_fn(nat) -> nat, i: nat) -> (j: nat)
    requires
        pilot_behavior(b), new_endpoint_locks_held(b(i).u), container_owner_held(b(i).u, ctn),
        forall|x: CpuId| #![trigger fair(x)] index_valid(NUM_CPUS, x) ==> weakly_fair_witness(b, x, pilot_enabled(x), any_label(), fair(x)),
        forall|k: nat| #![trigger b(k)] i <= k && b(k).label is ContainerLock && b(k).u.cpu_arr[b(k).cpu as int].owning_ctn == ctn
            ==> b(k).u.prc_mp[b(k).u.cpu_arr[b(k).cpu as int].current_prc->Some_0].depth >= depth,
    ensures i <= j, forall|k: nat| #![trigger b(k)] j <= k ==> !lock_order_conflict(b(k).u, ctn, depth),
{
    let j = if !lock_order_conflict(b(i).u, ctn, depth) { i } else {
        let h = b(i).u.ctn_mp[ctn].lock_state->WriteLocked_writer;
        assert(fair(h) == fair(h));
        container_holder_fair_implies_container_released(b, h, ctn, fair(h), i) + 1
    };
    assert forall|k: nat| #![trigger b(k)] j <= k implies !lock_order_conflict(b(k).u, ctn, depth) by {
        no_shallower_locker_implies_no_conflict_from(b, ctn, depth, j, k);
    };
    j
}
} // verus!
