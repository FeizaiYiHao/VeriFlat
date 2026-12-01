//! Round 17 (zombie reclamation): a zombie of a process that is not its container's root process is reclaimed once the
//! `kill_process` call of the killer that write-holds its marked process has returned.
use vstd::prelude::*;
use crate::*;
use crate::trace::*;
use crate::frame::*;
use crate::family_traced::*;
use crate::family_alloc::*;
use crate::family_new_thread::*;
use crate::family_cpu::*;
use crate::family_pci::*;
use crate::family_schedule::*;
use crate::family_env::*;
use crate::family_split_merge::*;
use crate::family_kill::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::kill_own::*;
use crate::family_new_process::*;
use crate::family_new_container::*;
use crate::family_reply_dangling::*;
use crate::family_exit::*;
use crate::exit_own::*;
use crate::family_offline::*;
use crate::family_ipc::*;
use crate::family_call_reply::*;
use crate::family_map_1g::*;
use crate::family_pci_bar::*;
use crate::family_map_2m::*;
use crate::family_iommu::*;
use crate::family_unmap_caller::*;
use crate::family_ipc_endpoint::*;
use crate::family_share_caller::*;
use crate::family_ipc_pages::*;
use crate::temporal::*;
use crate::world::*;

verus! {
/// Thread `t` is reclaimed: killed, or gone.
pub open spec fn zombie_reclaimed(t: RwLockThreadPtr) -> StatePred<Snap> {
    |s: Snap| !s.u.thread_map.dom().contains(t) || s.u.thread_map[t].state is KILLED
}

/// Thread `t` is absent at some index from `i` to `k`: a killed-thread reclaim step removed it. A later thread creation may
/// reuse the pointer, so absence at one index is not absence at every later one.
pub open spec fn removed_between(b: Execution<Snap>, t: RwLockThreadPtr, i: nat, k: nat) -> bool {
    exists|m: nat| #![trigger b(m)] i <= m <= k && !b(m).u.thread_map.dom().contains(t)
}

/// `t` is a thread of `p` that is killed, or a zombie of the non-root, marked process `p` that `w` write-holds.
pub open spec fn zombie_held_or_killed(u: KernelU, t: RwLockThreadPtr, p: RwLockProcessPtr, w: CpuId) -> bool {
    &&& u.thread_map.dom().contains(t) && u.thread_map[t].owning_proc == p
    &&& u.thread_map[t].state is KILLED || u.thread_map[t].state is ZOMBIE && u.process_map.dom().contains(p) && u.process_map[p].depth != 0
        && u.process_map[p].killed && u.process_map[p].lock_state == (LockStateU::WriteLocked { writer: w })
}

/// A world step keeps a zombie or killed thread with its process; a zombie stays a zombie or becomes killed, and a killed
/// thread stays killed or is removed by a killed-thread reclaim step.
pub proof fn world_step_implies_zombie_killed_threads_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, t: RwLockThreadPtr)
    requires
        kernel_u_ownership_wf(u), world_inv(u), world_label(l), labeled_step(l, u, u2, d), u.thread_map.dom().contains(t),
        u.thread_map[t].state is ZOMBIE || u.thread_map[t].state is KILLED,
    ensures
        u2.thread_map.dom().contains(t) && u2.thread_map[t].owning_proc == u.thread_map[t].owning_proc
            && (u2.thread_map[t].state is KILLED || u.thread_map[t].state is ZOMBIE && u2.thread_map[t].state is ZOMBIE)
        || !u2.thread_map.dom().contains(t) && u.thread_map[t].state is KILLED,
{
    if kill_label(l) || kc_label(l) { kill_step_implies_d_frame(u, u2, l, d); return; }
    if exit_label(l) { exit_step_implies_d_frame(u, u2, l, d); return; }
    if reply_dangling_label(l) { reply_dangling_step_implies_d_frame(u, u2, l, d); return; }
    if share_caller_step(u, l, d) { share_caller_step_implies_kill_frame(u, u2, l, d); }
    else if ipc_pages_step(u, l, d) { ipc_pages_step_implies_kill_frame(u, u2, l, d); }
    else if traced_label(l) { traced_step_implies_kill_frame(u, u2, l, d); }
    else if alloc_label(l) { alloc_step_implies_kill_frame(u, u2, l, d); }
    else if new_thread_label(l) { new_thread_step_implies_kill_frame(u, u2, l, d); }
    else if cpu_label(l) { cpu_step_implies_kill_frame(u, u2, l, d); }
    else if pci_label(l) { pci_step_implies_kill_frame(u, u2, l, d); }
    else if schedule_label(l) { schedule_step_implies_kill_frame(u, u2, l, d); }
    else if split_merge_label(l) { split_merge_step_implies_kill_frame(u, u2, l, d); }
    else if new_container_step(u, l, d) { new_container_step_implies_kill_frame(u, u2, l, d); }
    else if new_process_label(l) { new_process_step_implies_not_downgrader(u, u2, l, d); new_process_step_implies_kill_frame(u, u2, l, d); }
    else if offline_label(l) { offline_step_implies_frame(u, u2, l, d); }
    else if ipc_label(l) { ipc_step_implies_frame(u, u2, l, d); }
    else if call_reply_label(l) { call_reply_step_implies_kill_frame(u, u2, l, d); }
    else if map_1g_label(l) { map_1g_step_implies_kill_frame(u, u2, l, d); }
    else if pci_bar_label(l) { pci_bar_step_implies_kill_frame(u, u2, l, d); }
    else if map_2m_label(l) { map_2m_step_implies_kill_frame(u, u2, l, d); }
    else if iommu_label(l) { iommu_step_implies_kill_frame(u, u2, l, d); }
    else if unmap_caller_label(l) { unmap_caller_step_implies_kill_frame(u, u2, l, d); }
    else if ipc_endpoint_label(l) { ipc_endpoint_step_implies_frame(u, u2, l, d); }
    else { env_step_implies_kill_frame(u, u2, l, d); }
}

/// One step inside `w`'s kill keeps `t` with its process `p`, killed or a zombie of the non-root, marked process `p` that `w`
/// write-holds, or removes the killed `t`.
proof fn zombie_held_implies_zombie_held_or_killed_next(b: Execution<Snap>, n: nat, t: RwLockThreadPtr, p: RwLockProcessPtr, w: CpuId)
    requires world_behavior(b), world_inv(b(n).u), in_kill(b(n).u, w), zombie_held_or_killed(b(n).u, t, p, w),
    ensures zombie_held_or_killed(b(n + 1).u, t, p, w) || !b(n + 1).u.thread_map.dom().contains(t),
{
    let u = b(n).u;
    let u2 = b(n + 1).u;
    let l = b(n).label;
    let d = b(n).cpu;
    assert(world_step(b(n), b(n + 1)) && world_step(b(n + 1), b(n + 1 + 1)));
    world_step_implies_zombie_killed_threads_kept(u, u2, l, d, t);
    if u2.thread_map.dom().contains(t) && u2.thread_map[t].state is ZOMBIE {
        reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_zombie_wf);
        if kill_label(l) || kc_label(l) || exit_label(l) || reply_dangling_label(l) {
            if kill_label(l) || kc_label(l) { kill_step_implies_d_frame(u, u2, l, d); }
            else if exit_label(l) { exit_step_implies_d_frame(u, u2, l, d); }
            else { reply_dangling_step_implies_d_frame(u, u2, l, d); }
        } else {
            if share_caller_step(u, l, d) { share_caller_step_implies_kill_frame(u, u2, l, d); }
            else if ipc_pages_step(u, l, d) { ipc_pages_step_implies_kill_frame(u, u2, l, d); }
            else if traced_label(l) { traced_step_implies_kill_frame(u, u2, l, d); }
            else if alloc_label(l) { alloc_step_implies_kill_frame(u, u2, l, d); }
            else if new_thread_label(l) { new_thread_step_implies_kill_frame(u, u2, l, d); }
            else if cpu_label(l) { cpu_step_implies_kill_frame(u, u2, l, d); }
            else if pci_label(l) { pci_step_implies_kill_frame(u, u2, l, d); }
            else if schedule_label(l) { schedule_step_implies_kill_frame(u, u2, l, d); }
            else if split_merge_label(l) { split_merge_step_implies_kill_frame(u, u2, l, d); }
            else if new_container_step(u, l, d) { new_container_step_implies_kill_frame(u, u2, l, d); }
            else if new_process_label(l) { new_process_step_implies_not_downgrader(u, u2, l, d); new_process_step_implies_kill_frame(u, u2, l, d); }
            else if offline_label(l) { offline_step_implies_frame(u, u2, l, d); }
            else if ipc_label(l) { ipc_step_implies_frame(u, u2, l, d); }
            else if call_reply_label(l) { call_reply_step_implies_kill_frame(u, u2, l, d); }
            else if map_1g_label(l) { map_1g_step_implies_kill_frame(u, u2, l, d); }
            else if pci_bar_label(l) { pci_bar_step_implies_kill_frame(u, u2, l, d); }
            else if map_2m_label(l) { map_2m_step_implies_kill_frame(u, u2, l, d); }
            else if iommu_label(l) { iommu_step_implies_kill_frame(u, u2, l, d); }
            else if unmap_caller_label(l) { unmap_caller_step_implies_kill_frame(u, u2, l, d); }
            else if ipc_endpoint_label(l) { ipc_endpoint_step_implies_frame(u, u2, l, d); }
            else { env_step_implies_kill_frame(u, u2, l, d); }
        }
    }
}

/// While `w` stays inside its kill from `i` to `n`, `t` stays with its process `p`, killed or a zombie of the non-root,
/// marked process `p` that `w` write-holds, unless it was removed at some index in between.
proof fn killer_inside_implies_zombie_held_or_killed(b: Execution<Snap>, t: RwLockThreadPtr, p: RwLockProcessPtr, w: CpuId, i: nat, n: nat)
    requires
        world_behavior(b), world_quiescent(b(0).u), i <= n, zombie_held_or_killed(b(i).u, t, p, w),
        forall|m: nat| #![trigger b(m)] i <= m < n ==> in_kill(b(m).u, w),
    ensures zombie_held_or_killed(b(n).u, t, p, w) || removed_between(b, t, i, n),
    decreases n - i,
{
    if n > i {
        let m = (n - 1) as nat;
        killer_inside_implies_zombie_held_or_killed(b, t, p, w, i, m);
        if removed_between(b, t, i, m) {
            let m0 = choose|m0: nat| #![trigger b(m0)] i <= m0 <= m && !b(m0).u.thread_map.dom().contains(t);
            assert(i <= m0 <= n && !b(m0).u.thread_map.dom().contains(t));
        } else {
            world_quiescent_implies_world_inv(b(0).u);
            world_behavior_implies_world_inv_kept(b, 0, m);
            assert(in_kill(b(m).u, w));
            zombie_held_implies_zombie_held_or_killed_next(b, m, t, p, w);
            if !b(n).u.thread_map.dom().contains(t) { assert(i <= n <= n && !b(n).u.thread_map.dom().contains(t)); }
        }
    }
}

/// The first index after `i` at which `w` is outside its kill, given one; `w` is inside at every index before it.
proof fn first_outside_kill(b: Execution<Snap>, w: CpuId, i: nat, k: nat) -> (j: nat)
    requires i <= k, in_kill(b(i).u, w), !in_kill(b(k).u, w),
    ensures i < j <= k, in_kill(b((j - 1) as nat).u, w), !in_kill(b(j).u, w), forall|m: nat| #![trigger b(m)] i <= m < j ==> in_kill(b(m).u, w),
    decreases k - i,
{ if !in_kill(b(i + 1).u, w) { i + 1 } else { first_outside_kill(b, w, i + 1, k) } }

/// A killed thread stays killed at every later index of a world behaviour from a quiescent start, unless it is removed at
/// some index in between.
pub proof fn killed_thread_implies_killed_later(b: Execution<Snap>, t: RwLockThreadPtr, n: nat, k: nat)
    requires world_behavior(b), world_quiescent(b(0).u), n <= k, b(n).u.thread_map.dom().contains(t), b(n).u.thread_map[t].state is KILLED,
    ensures b(k).u.thread_map.dom().contains(t) && b(k).u.thread_map[t].state is KILLED || removed_between(b, t, n, k),
    decreases k - n,
{
    if k > n {
        let m = (k - 1) as nat;
        killed_thread_implies_killed_later(b, t, n, m);
        if removed_between(b, t, n, m) {
            let m0 = choose|m0: nat| #![trigger b(m0)] n <= m0 <= m && !b(m0).u.thread_map.dom().contains(t);
            assert(n <= m0 <= k && !b(m0).u.thread_map.dom().contains(t));
        } else {
            world_quiescent_implies_world_inv(b(0).u);
            world_behavior_implies_world_inv_kept(b, 0, m);
            assert(world_step(b(m), b(m + 1)));
            world_step_implies_zombie_killed_threads_kept(b(m).u, b(m + 1).u, b(m).label, b(m).cpu, t);
            if !b(k).u.thread_map.dom().contains(t) { assert(n <= k <= k && !b(k).u.thread_map.dom().contains(t)); }
        }
    }
}

/// In a world behaviour from a quiescent start, take a zombie `t` of a process `p` that is not its container's root
/// process, and the killer `w` that write-holds `p` at `i`. Once `w`'s `kill_process` call has returned, at `j`, `t` is
/// reclaimed at every later index `k`: killed or gone there, or removed by a killed-thread reclaim step at some index from `i`
/// to `k` (a later thread creation may reuse its pointer).
///
/// Root-process zombies are out of scope. A zombie of a container's root process (depth 0) waits for a `kill_container`
/// of its container (`kernel_u_thread_zombie_wf`), and the world leaves `kill_container` out: no world label runs a
/// `KillContainer*` step, and `thread_wf_at` forbids `KillContainer` progress. So no world behaviour reclaims such a
/// zombie. In world behaviours it can only arise from a start state whose container is already marked, because the
/// refused exit makes a root thread a zombie only under a container mark (`thread_exit_refused`), and only
/// `kill_container` steps set one.
pub proof fn world_zombie_killer_returned_implies_zombie_reclaimed(b: Execution<Snap>, t: RwLockThreadPtr, w: CpuId, i: nat, j: nat, k: nat)
    requires
        world_behavior(b), world_quiescent(b(0).u), i <= j, j <= k,
        b(i).u.thread_map.dom().contains(t), b(i).u.thread_map[t].state is ZOMBIE,
        b(i).u.process_map[b(i).u.thread_map[t].owning_proc].depth != 0,
        b(i).u.process_map[b(i).u.thread_map[t].owning_proc].lock_state == (LockStateU::WriteLocked { writer: w }),
        !in_kill(b(j).u, w),
    ensures zombie_reclaimed(t)(b(k)) || removed_between(b, t, i, k),
{
    let p = b(i).u.thread_map[t].owning_proc;
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, i);
    assert(world_step(b(i), b(i + 1)));
    assert(b(i).u.process_map.dom().contains(p) && b(i).u.process_map[p].killed) by { reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_thread_zombie_wf); };
    let j0 = first_outside_kill(b, w, i, j);
    killer_inside_implies_zombie_held_or_killed(b, t, p, w, i, j0);
    if removed_between(b, t, i, j0) {
        let m0 = choose|m0: nat| #![trigger b(m0)] i <= m0 <= j0 && !b(m0).u.thread_map.dom().contains(t);
        assert(i <= m0 <= k && !b(m0).u.thread_map.dom().contains(t));
    } else {
        world_behavior_implies_world_inv_kept(b, 0, j0);
        killed_thread_implies_killed_later(b, t, j0, k);
        if removed_between(b, t, j0, k) {
            let m0 = choose|m0: nat| #![trigger b(m0)] j0 <= m0 <= k && !b(m0).u.thread_map.dom().contains(t);
            assert(i <= m0 <= k && !b(m0).u.thread_map.dom().contains(t));
        }
    }
}
}
