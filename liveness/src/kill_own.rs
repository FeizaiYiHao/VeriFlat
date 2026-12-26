//! Round 8: every step of `kill_process` proves what its killer `d` owes the kill invariants (`kill_own_post`) and leaves
//! the tables alone or changes only the empty target's (`kill_table_post`), one lemma per step.
use vstd::prelude::*;
use crate::*;
use crate::kc_kernel::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::family_kill::*;
use crate::kill_steps::*;
use crate::reclaim::*;
use crate::kill_container::*;
use crate::run_queue::outside_progress_none;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_noninterference::ni_kill_empty::*;

verus! {
/// An element of `s.push(x)` is an element of `s` or `x`.
pub proof fn push_contains_implies_contains_or_last<A>(s: Seq<A>, x: A, y: A)
    ensures s.push(x).contains(y) <==> (s.contains(y) || y == x),
{
    if s.contains(y) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
        assert(s.push(x)[i] == y);
    }
    if y == x { assert(s.push(x)[s.len() as int] == x); }
    if s.push(x).contains(y) {
        let j = choose|j: int| 0 <= j < s.push(x).len() && s.push(x)[j] == y;
        if j < s.len() { assert(s[j] == y); }
    }
}

/// A middle kill step starts from a killer walking processes that holds what its walk needs, away from its own process.
pub proof fn kill_step_pre_implies_kill_holds(u: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), kill_process_middle_step_pre(u, d),
    ensures
        in_kill(u, d), kill_walking(u, d), kill_holds(u, d), kill_walk_holds(u, d), kill_ctn(u, d) ==> kc_holds(u, d),
        kill_process_target(u, d) != kill_own(u, d), kill_killer(u, d) == u.cpu_arr[d as int].current_thrd->Some_0,
        u.thrd_mp.dom().contains(kill_killer(u, d)), proc_wf_at(u, kill_process_target(u, d)), proc_wf_at(u, kill_own(u, d)),
{
    reveal(kill_process_middle_step_pre);
    assert(in_kill(u, d));
    assert(kill_walking(u, d));
    kill_holds_at(u, d);
    proc_wf_at_of(u, kill_process_target(u, d));
    proc_wf_at_of(u, kill_own(u, d));
}

/// Inside a kill walking processes the killer moves to a process kill record of the same kind.
pub proof fn in_kill_implies_killer_at(u: KernelU, d: CpuId, p: RwLockProcessPtr, st: KillStage)
    requires in_kill(u, d), kill_walking(u, d),
    ensures
        kill_process_killer_at(u, d, p, st).syscall_progress is Some,
        kill_process_killer_at(u, d, p, st).syscall_progress->Some_0 is KillProcess || kill_process_killer_at(u, d, p, st).syscall_progress->Some_0 is KillContainer,
        (kill_process_killer_at(u, d, p, st).syscall_progress->Some_0 is KillContainer) == kill_ctn(u, d),
        kill_ctn(u, d) ==> kill_process_killer_at(u, d, p, st).syscall_progress == Some(SyscallProgress::KillContainer {
            ctn_ptr: kc_target(u, d), stage: ContainerKillStage::Process { prc_ptr: p, stage: st } }),
        !kill_ctn(u, d) ==> kill_process_killer_at(u, d, p, st).syscall_progress == kill_process_progress(p, st),
        kill_process_killer_at(u, d, p, st) == (ThreadU { syscall_progress: kill_process_killer_at(u, d, p, st).syscall_progress, ..cur_thread(u, d) }),
{}

/// A step that keeps the killer's cpu, target, and the lock, mark, ancestors, and container of every process, and every
/// container's shape, keeps the killer's holds, given the facts of its new stage, every process it marked on its walk, and
/// every container it marked on its chain.
proof fn kill_same_target_implies_holds(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kill_world_inv(u), in_kill(u, d), kill_walking(u, d), kill_holds(u, d), kill_process_target(u, d) != kill_own(u, d),
        u2.cpu_arr[d as int] == u.cpu_arr[d as int], in_kill(u2, d), kill_walking(u2, d), cur_thread(u2, d).lock_state == cur_thread(u, d).lock_state,
        kill_process_target(u2, d) == kill_process_target(u, d), kill_stage_ok(u2, d), u2.prc_mp.dom() == u.prc_mp.dom(),
        kill_ctn(u2, d) == kill_ctn(u, d), kill_ctn(u, d) ==> kc_target(u2, d) == kc_target(u, d), ctns_shape_same(u, u2),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp[p].lock_state == u.prc_mp[p].lock_state
            && u2.prc_mp[p].being_killed == u.prc_mp[p].being_killed && u2.prc_mp[p].uppertree_seq == u.prc_mp[p].uppertree_seq
            && u2.prc_mp[p].owning_ctn == u.prc_mp[p].owning_ctn,
    ensures
        kill_holds(u2, d),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
            u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d })
                ==> in_kill(u2, d) && kill_on_path(u2, d, p),
        forall|x: RwLockContainerPtr| #![trigger u2.ctn_mp[x].being_killed]
            u2.ctn_mp.dom().contains(x) && u2.ctn_mp[x].being_killed && u2.ctn_mp[x].lock_state == (LockStateU::WriteLocked { writer: d })
                ==> in_kill(u2, d) && kill_ctn(u2, d) && kc_on_chain(u2, d, x),
{
    let tp = kill_process_target(u, d);
    let pp = kill_own(u, d);
    assert(kill_walk_holds(u, d));
    assert(kill_own(u2, d) == pp);
    assert(u2.prc_mp[pp].lock_state == u.prc_mp[pp].lock_state && u2.prc_mp[pp].being_killed == u.prc_mp[pp].being_killed);
    assert(u2.prc_mp[tp].lock_state == u.prc_mp[tp].lock_state && u2.prc_mp[tp].uppertree_seq == u.prc_mp[tp].uppertree_seq);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q)]
        u2.prc_mp.dom().contains(q) && u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q) && (kill_ctn(u2, d) || u2.prc_mp[q].uppertree_seq.contains(pp))
        implies u2.prc_mp[q].being_killed && u2.prc_mp[q].lock_state == (LockStateU::WriteLocked { writer: d }) by {
        assert(u.prc_mp[tp].uppertree_seq.contains(q));
        assert(kill_ctn(u, d) || u.prc_mp[q].uppertree_seq.contains(pp));
    };
    if kill_ctn(u, d) { ctns_shape_same_implies_kc_holds_kept(u, u2, d); }
    assert(kill_walk_holds(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
        u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(u.prc_mp[p].being_killed && u.prc_mp[p].lock_state == u2.prc_mp[p].lock_state);
        assert(kill_on_path(u, d, p));
        if p != tp { assert(kill_ctn(u, d) || u.prc_mp[p].uppertree_seq.contains(pp)); }
    };
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
}

/// Removing thread `v` from the threads of `tp`, which listed it, and changing no other process shape keeps the process
/// tree well formed.
pub proof fn owned_removed_implies_processes_wf(u: KernelU, u2: KernelU, tp: RwLockProcessPtr, v: RwLockThreadPtr)
    requires
        kernel_u_ownership_wf(u), processes_wf(u), u.prc_mp.dom().contains(tp), u.prc_mp[tp].owned_thrds.contains(v),
        u2.prc_mp.dom() == u.prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && p != tp ==> u2.prc_mp[p] == (ProcessU { quota_4k: u2.prc_mp[p].quota_4k, ..u.prc_mp[p] }),
        u2.prc_mp[tp].parent == u.prc_mp[tp].parent && u2.prc_mp[tp].children == u.prc_mp[tp].children,
        u2.prc_mp[tp].uppertree_seq == u.prc_mp[tp].uppertree_seq && u2.prc_mp[tp].depth == u.prc_mp[tp].depth,
        u2.prc_mp[tp].zombie == u.prc_mp[tp].zombie && (u2.prc_mp[tp].pt is Some) == (u.prc_mp[tp].pt is Some)
            || u2.prc_mp[tp].zombie && u2.prc_mp[tp].owned_thrds.len() == 0,
        u2.prc_mp[tp].owned_thrds == u.prc_mp[tp].owned_thrds.remove_value(v),
        forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && t != v && !(u.thrd_mp[t].state is DANGLING)
            ==> u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc && !(u2.thrd_mp[t].state is DANGLING),
    ensures processes_wf(u2),
{
    reveal(kernel_u_process_threads_wf);
    proc_wf_at_of(u, tp);
    no_dup_remove_value_implies_removed(u.prc_mp[tp].owned_thrds, v);
    assert(u.thrd_mp[v].owning_prc == tp);
    assert forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u2, p)] u2.prc_mp.dom().contains(p) implies proc_wf_at(u2, p) by {
        proc_wf_at_of(u, p);
        let b = u2.prc_mp[p];
        assert forall|ch: RwLockProcessPtr| #![trigger b.children.contains(ch)] b.children.contains(ch)
            implies u2.prc_mp.dom().contains(ch) && u2.prc_mp[ch].parent == Some(p) && u2.prc_mp[ch].uppertree_seq == b.uppertree_seq.push(p) by {
            assert(u.prc_mp[p].children.contains(ch));
        };
        if b.parent is Some { assert(u.prc_mp[p].parent == b.parent); }
        assert forall|q: RwLockProcessPtr| #![trigger b.uppertree_seq.contains(q)] b.uppertree_seq.contains(q) && u2.prc_mp.dom().contains(q)
            implies u2.prc_mp[q].uppertree_seq.len() < b.uppertree_seq.len() by { assert(u.prc_mp[p].uppertree_seq.contains(q)); };
        assert forall|t: RwLockThreadPtr| #![trigger b.owned_thrds.contains(t)] b.owned_thrds.contains(t)
            implies !(u2.thrd_mp[t].state is DANGLING) && u2.thrd_mp[t].owning_prc == p by {
            assert(u.prc_mp[p].owned_thrds.contains(t));
            assert(u.thrd_mp.dom().contains(t) && u.thrd_mp[t].owning_prc == p);
            if t == v { assert(p == tp); }
        };
    };
}

/// Two processes are not each other's ancestors.
proof fn ancestors_acyclic(u: KernelU, p: RwLockProcessPtr, q: RwLockProcessPtr)
    requires processes_wf(u), u.prc_mp.dom().contains(p), u.prc_mp.dom().contains(q),
    ensures !(u.prc_mp[p].uppertree_seq.contains(q) && u.prc_mp[q].uppertree_seq.contains(p)), !u.prc_mp[p].uppertree_seq.contains(p),
{
    proc_wf_at_of(u, p);
    proc_wf_at_of(u, q);
}

// ---------------------------------------------------------------------------------------------------------------------
// One lemma per step.

proof fn kill_enter_implies_post(u: KernelU, u2: KernelU, d: CpuId, child_index: usize)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessEnter { child_index }, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step);
    reveal(kernel_u_cpu_ownership_wf);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let cpu = u.cpu_arr[d as int];
    let pp = cpu.current_prc->Some_0;
    let k = cpu.current_thrd->Some_0;
    let ch = u.prc_mp[pp].children[child_index as int];
    proc_wf_at_of(u, pp);
    assert(u.prc_mp[pp].children.contains(ch));
    proc_wf_at_of(u, ch);
    push_contains_implies_contains_or_last(u.prc_mp[pp].uppertree_seq, pp, pp);
    ancestors_acyclic(u, pp, pp);
    assert(ch != pp) by { assert(u.prc_mp[ch].uppertree_seq.len() == u.prc_mp[pp].uppertree_seq.len() + 1); };
    assert(!in_kill(u, d));
    assert(in_kill(u2, d));
    assert(kill_process_target(u2, d) == ch && kill_process_stage(u2, d) == KillStage::Walk && kill_own(u2, d) == pp);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q)]
        u2.prc_mp.dom().contains(q) && u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q) && u2.prc_mp[q].uppertree_seq.contains(pp)
        implies u2.prc_mp[q].being_killed && u2.prc_mp[q].lock_state == (LockStateU::WriteLocked { writer: d }) by {
        push_contains_implies_contains_or_last(u.prc_mp[pp].uppertree_seq, pp, q);
        ancestors_acyclic(u, pp, q);
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
        u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        if p != ch && p != pp { assert(u.prc_mp[p].being_killed); }
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_wf_at(u2.thrd_mp[t]) by {
        if t != k { assert(thread_wf_at(u.thrd_mp[t])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
}

proof fn kill_mark_child_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessMarkChild, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_mark_child_step); reveal(kernel_u_process_children_wf); reveal(kernel_u_cpu_ownership_wf);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let pp = kill_own(u, d);
    let t = u.prc_mp[tp];
    let k = kill_killer(u, d);
    let ch = t.children[0];
    assert(t.children.contains(ch));
    proc_wf_at_of(u, ch);
    ancestors_acyclic(u, ch, ch);
    push_contains_implies_contains_or_last(t.uppertree_seq, tp, pp);
    in_kill_implies_killer_at(u, d, ch, KillStage::Walk);
    if kill_ctn(u, d) {
        assert(u.prc_mp[ch].owning_ctn == u.prc_mp[tp].owning_ctn);
        assert(u.prc_mp[pp].owning_ctn == kill_own_ctn(u, d));
        assert(kc_target(u, d) != kill_own_ctn(u, d));
    }
    assert(ch != pp && ch != tp);
    assert(in_kill(u2, d) && kill_walking(u2, d));
    assert(kill_process_target(u2, d) == ch && kill_process_stage(u2, d) == KillStage::Walk && kill_own(u2, d) == pp);
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q)]
        u2.prc_mp.dom().contains(q) && u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q) && (kill_ctn(u2, d) || u2.prc_mp[q].uppertree_seq.contains(pp))
        implies u2.prc_mp[q].being_killed && u2.prc_mp[q].lock_state == (LockStateU::WriteLocked { writer: d }) by {
        push_contains_implies_contains_or_last(t.uppertree_seq, tp, q);
    };
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    if kill_ctn(u, d) { ctns_shape_same_implies_kc_holds_kept(u, u2, d); }
    assert(kill_walk_holds(u2, d));
    assert(kill_holds(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
        u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        if p != ch {
            assert(u.prc_mp[p].being_killed && kill_on_path(u, d, p));
            push_contains_implies_contains_or_last(t.uppertree_seq, tp, p);
        }
    };
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_dangling_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u),
        labeled_step(StepLabel::KillProcessDangling, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_make_dangling_step); reveal(kernel_u_progress_only_running_wf); reveal(kernel_u_cpu_ownership_wf);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let t = u.prc_mp[tp];
    let k = kill_killer(u, d);
    let v = t.owned_thrds[0];
    assert(t.owned_thrds.contains(v));
    assert(thread_wf_at(u.thrd_mp[v]));
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(u.thrd_mp[k].state is RUNNING && u.thrd_mp[v].syscall_progress is None);
    assert(v != k);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != v { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    owned_removed_implies_processes_wf(u, u2, tp, v);
    assert(tables_kept(u, u2));
}

/// Cutting the waiting first thread loose wakes its live caller onto shard `d`.
proof fn kill_dangling_caller_woken_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u),
        labeled_step(StepLabel::KillProcessDanglingCallerWoken, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_dangling_caller_woken_step); reveal(kernel_u_progress_only_running_wf); reveal(kernel_u_cpu_ownership_wf);
    kill_step_pre_implies_kill_holds(u, d);
    let tp = kill_process_target(u, d);
    let t = u.prc_mp[tp];
    let k = kill_killer(u, d);
    let v = t.owned_thrds[0];
    let c = kill_process_victim_caller(u, d);
    assert(t.owned_thrds.contains(v));
    assert(thread_wf_at(u.thrd_mp[v]) && thread_wf_at(u.thrd_mp[c]));
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(u.thrd_mp[k].state is RUNNING && u.thrd_mp[v].syscall_progress is None && u.thrd_mp[c].syscall_progress is None);
    assert(v != k && c != k);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom() && u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != v && t2 != c { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    owned_removed_implies_processes_wf(u, u2, tp, v);
    assert(tables_kept(u, u2));
}

/// Cutting the waiting first thread loose frees its dead caller, which was unlocked or write-held by `d`.
proof fn kill_dangling_caller_freed_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u),
        labeled_step(StepLabel::KillProcessDanglingCallerFreed, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_dangling_caller_freed_step); reveal(kernel_u_progress_only_running_wf); reveal(kernel_u_cpu_ownership_wf);
    kill_step_pre_implies_kill_holds(u, d);
    let tp = kill_process_target(u, d);
    let t = u.prc_mp[tp];
    let k = kill_killer(u, d);
    let v = t.owned_thrds[0];
    let c = kill_process_victim_caller(u, d);
    let pp = kill_own(u, d);
    assert(t.owned_thrds.contains(v));
    assert(thread_wf_at(u.thrd_mp[v]));
    assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(u.thrd_mp[k].state is RUNNING && u.thrd_mp[v].syscall_progress is None);
    assert(v != k && c != k && c != v);
    assert(u.prc_mp[pp].lock_state == (LockStateU::WriteLocked { writer: d }));
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom().remove(c) && u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != v { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    owned_removed_implies_processes_wf(u, u2, tp, v);
    assert(tables_kept(u, u2));
}

/// A descriptor step of the waiting first thread, or the step write-locking it with its dead caller, has the reclaim frame.
proof fn kill_waiting_implies_post(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(l, u, u2, d),
        l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller
            || l is KillProcessLockDeadCaller,
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    kill_waiting_step_implies_reclaim_frame(u, u2, l, d);
    kill_reclaim_frame_implies_post(u, u2, d);
}

proof fn kill_mark_thread_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessMarkThread, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_mark_thread_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let t = u.prc_mp[tp];
    let k = kill_killer(u, d);
    let v = t.owned_thrds[0];
    assert(t.owned_thrds.contains(v));
    assert(thread_wf_at(u.thrd_mp[v]));
    assert(v != k);
    in_kill_implies_killer_at(u, d, tp, KillStage::Thread { thrd_ptr: v });
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == (KillStage::Thread { thrd_ptr: v }));
    assert(kill_victim_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != v && t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_dequeue_scheduled_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessDequeueScheduled, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_kill_scheduled_victim_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let k = kill_killer(u, d);
    let v = kill_process_stage(u, d)->Thread_thrd_ptr;
    assert(v != k);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(kill_victim_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        assert(thread_wf_at(u.thrd_mp[t2]));
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_dequeue_endpoint_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessDequeueEndpoint, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_kill_waiting_victim_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let k = kill_killer(u, d);
    let v = kill_process_stage(u, d)->Thread_thrd_ptr;
    assert(v != k);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(kill_victim_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        assert(thread_wf_at(u.thrd_mp[t2]));
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

/// The mark step write-locks and marks the cpu running the victim, which runs a thread that `d` write-holds and that records
/// no progress, as the cpu is unlocked; nothing else changes.
proof fn kill_mark_cpu_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), outside_progress_none(u), labeled_step(StepLabel::KillProcessMarkCpu, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_mark_running_victim_cpu_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_running_thread_cpu_wf);
    kill_step_pre_implies_kill_holds(u, d);
    let k = kill_killer(u, d);
    let v = kill_process_stage(u, d)->Thread_thrd_ptr;
    let r = u.thrd_mp[v].state->RUNNING_cpu_id;
    assert(v != k);
    assert(kill_victim_ok(u, d));
    assert(u.cpu_arr[r as int].current_thrd == Some(v) && u.thrd_mp.dom().contains(v));
    assert(cur_thread(u, r).syscall_progress is None);
    assert(victim_cpu_of(u, r, d));
    assert(u2.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(u2.thrd_mp == u.thrd_mp && u2.prc_mp == u.prc_mp && u2.ctn_mp == u.ctn_mp && u2.edp_mp == u.edp_mp);
    assert(victim_cpu_changed(u, u2, r, d));
    assert(in_kill(u2, d) && kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(kill_victim_ok(u2, d));
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_cpu_to_idle_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessCpuToIdle, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_kill_running_victim_step);
    reveal(kernel_u_cpu_ownership_wf);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let k = kill_killer(u, d);
    let v = kill_process_stage(u, d)->Thread_thrd_ptr;
    let r = u.thrd_mp[v].state->RUNNING_cpu_id;
    assert(v != k);
    assert(kill_victim_ok(u, d));
    assert(u.cpu_arr[r as int].current_thrd == Some(v)) by { reveal(kernel_u_running_thread_cpu_wf); };
    assert(cur_thread(u, r).syscall_progress is None);
    assert(victim_cpu_of(u, r, d));
    assert(victim_cpu_changed(u, u2, r, d));
    assert(u2.cpu_arr[d as int] == u.cpu_arr[d as int]);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(kill_victim_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        assert(thread_wf_at(u.thrd_mp[t2]));
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_zombie_victim_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessZombieVictim, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_kill_zombie_victim_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let k = kill_killer(u, d);
    let v = kill_process_stage(u, d)->Thread_thrd_ptr;
    assert(v != k);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(kill_victim_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        assert(thread_wf_at(u.thrd_mp[t2]));
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_unlink_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessUnlink, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_unlink_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let k = kill_killer(u, d);
    let v = kill_process_stage(u, d)->Thread_thrd_ptr;
    assert(v != k);
    in_kill_implies_killer_at(u, d, tp, KillStage::Walk);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == KillStage::Walk);
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    owned_removed_implies_processes_wf(u, u2, tp, v);
    assert(tables_kept(u, u2));
}

proof fn kill_lock_table_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessLockTable, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_lock_table_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let k = kill_killer(u, d);
    in_kill_implies_killer_at(u, d, tp, KillStage::Reclaim { flushed: false });
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == (KillStage::Reclaim { flushed: false }));
    assert(kill_stage_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(table_killer(u2, d) && table_killer_proc(u2, d) == tp);
    assert(kill_target_table_step(u, u2, d, tp));
}

proof fn kill_table_hidden_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessTableHidden, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(kill_stage_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(table_killer(u2, d) && table_killer_proc(u2, d) == tp);
    assert(kill_target_table_step(u, u2, d, tp));
}

proof fn kill_tlb_cleared_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessTlbCleared, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kernel_u_cpu_tlb_pcid_flushed);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(u2.prc_mp == u.prc_mp && u2.thrd_mp == u.thrd_mp && u2.cpu_arr == u.cpu_arr);
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_flushed_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessFlushed, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_record_flush_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let k = kill_killer(u, d);
    in_kill_implies_killer_at(u, d, tp, KillStage::Reclaim { flushed: true });
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == (KillStage::Reclaim { flushed: true }));
    assert(kill_stage_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_iommu_leaf_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessIommuLeaf, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kernel_u_process_iommu_leaf_removed);
    reveal(kill_process_iommu_leaf_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(in_kill(u2, d) && kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(kill_stage_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(table_killer(u2, d) && table_killer_proc(u2, d) == kill_process_target(u, d));
    assert(kill_target_table_step(u, u2, d, kill_process_target(u, d)));
}

proof fn kill_refund_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessRefund, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_refund_step); reveal(kernel_u_process_quota_increased);
    reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(u2.thrd_mp == u.thrd_mp && u2.cpu_arr == u.cpu_arr);
    let killer_prc_ptr = u.cpu_arr[d as int].current_prc->Some_0;
    assert(forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && p != killer_prc_ptr ==> u2.prc_mp[p] == u.prc_mp[p]);
    assert(u.prc_mp.dom().contains(killer_prc_ptr) ==> u2.prc_mp[killer_prc_ptr]
        == (ProcessU { quota_4k: u2.prc_mp[killer_prc_ptr].quota_4k, quota_2m: u2.prc_mp[killer_prc_ptr].quota_2m, quota_1g: u2.prc_mp[killer_prc_ptr].quota_1g, ..u.prc_mp[killer_prc_ptr] }));
    assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
        && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids by {};
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_quota_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessQuota, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_return_quota_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let k = kill_killer(u, d);
    let st = kill_process_stage(u, d);
    let size = kill_process_quota_stage_after(st)->Some_0->Quota_returned;
    in_kill_implies_killer_at(u, d, tp, KillStage::Quota { returned: size });
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == (KillStage::Quota { returned: size }));
    assert(kill_stage_flushed(st));
    assert(kill_stage_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_unlock_table_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessUnlockTable, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_unlock_table_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let k = kill_killer(u, d);
    in_kill_implies_killer_at(u, d, tp, KillStage::TablesEmptied);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == KillStage::TablesEmptied);
    assert(kill_stage_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(table_killer(u, d) && table_killer_proc(u, d) == tp && !table_killer(u2, d));
    assert(kill_target_table_step(u, u2, d, tp));
}

proof fn kill_zombify_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessZombify, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_zombify_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let k = kill_killer(u, d);
    in_kill_implies_killer_at(u, d, tp, KillStage::Retire);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == KillStage::Retire);
    assert(kill_stage_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(!table_present(u2, tp) && !table_killer(u, d) && !table_killer(u2, d));
    assert(kill_target_table_step(u, u2, d, tp));
}

proof fn kill_zombie_retire_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessZombieRetire, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_start_retire_zombie_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let tp = kill_process_target(u, d);
    let k = kill_killer(u, d);
    in_kill_implies_killer_at(u, d, tp, KillStage::Retire);
    assert(in_kill(u2, d) && kill_process_target(u2, d) == tp && kill_process_stage(u2, d) == KillStage::Retire);
    assert(kill_stage_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_retire_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessRetire, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    if kill_ctn(u, d) { kill_retire_in_container_kill_implies_post(u, u2, d); } else { kill_retire_in_process_kill_implies_post(u, u2, d); }
}

/// `kill_retire_implies_post` for a container kill; split by the kind of kill, which the retire step's refund branches on.
proof fn kill_retire_in_container_kill_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessRetire, u, u2, d), kill_ctn(u, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_retire_step); reveal(kernel_u_process_ownership_wf); reveal(kernel_u_cpu_ownership_wf);
    kill_step_pre_implies_kill_holds(u, d);
    let tp = kill_process_target(u, d);
    let pp = kill_own(u, d);
    let t = u.prc_mp[tp];
    let k = kill_killer(u, d);
    let par = t.parent->Some_0;
    assert(u.prc_mp.dom().contains(par) && t.uppertree_seq == u.prc_mp[par].uppertree_seq.push(par));
    proc_wf_at_of(u, par);
    ancestors_acyclic(u, tp, tp);
    ancestors_acyclic(u, par, par);
    push_contains_implies_contains_or_last(u.prc_mp[par].uppertree_seq, par, pp);
    push_contains_implies_contains_or_last(u.prc_mp[par].uppertree_seq, par, par);
    assert(par != tp);
    assert(u.prc_mp[par].owning_ctn == u.prc_mp[tp].owning_ctn);
    assert(u.prc_mp[pp].owning_ctn == kill_own_ctn(u, d));
    assert(kc_target(u, d) != kill_own_ctn(u, d));
    assert(par != pp);
    assert(u.prc_mp[par].being_killed || par == pp);
    assert(u.prc_mp[par].lock_state == (LockStateU::WriteLocked { writer: d }));
    in_kill_implies_killer_at(u, d, par, KillStage::Walk);
    assert(in_kill(u2, d) && kill_walking(u2, d) && kill_process_target(u2, d) == par && kill_process_stage(u2, d) == KillStage::Walk && kill_own(u2, d) == pp);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom().remove(tp));
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u2.prc_mp.dom().contains(p) implies {
        &&& u2.prc_mp[p].lock_state == u.prc_mp[p].lock_state && u2.prc_mp[p].being_killed == u.prc_mp[p].being_killed
        &&& u2.prc_mp[p].uppertree_seq == u.prc_mp[p].uppertree_seq && u2.prc_mp[p].depth == u.prc_mp[p].depth
        &&& u2.prc_mp[p].parent == u.prc_mp[p].parent && u2.prc_mp[p].owned_thrds == u.prc_mp[p].owned_thrds
        &&& u2.prc_mp[p].zombie == u.prc_mp[p].zombie && u2.prc_mp[p].pt == u.prc_mp[p].pt
        &&& u2.prc_mp[p].children == (if p == par { u.prc_mp[p].children.remove_value(tp) } else { u.prc_mp[p].children })
        &&& p != par ==> proc_kview(u2.prc_mp[p]) == proc_kview(ProcessU { quota_4k: u2.prc_mp[p].quota_4k, ..u.prc_mp[p] })
        &&& u2.prc_mp[p].quota_4k != u.prc_mp[p].quota_4k ==> p == u.cpu_arr[d as int].current_prc->Some_0
    } by {};
    assert(u.prc_mp.dom().contains(u.cpu_arr[d as int].current_prc->Some_0)
        && u.prc_mp[u.cpu_arr[d as int].current_prc->Some_0].lock_state == (LockStateU::WriteLocked { writer: d })) by { reveal(kill_process_middle_step_pre); };
    // kill_d_frame: a process another cpu holds is not the parent, so only its subtree set changes.
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d)
        implies u2.prc_mp.dom().contains(p) && proc_kview(u2.prc_mp[p]) == proc_kview(u.prc_mp[p]) by {};
    // The killer's holds at the parent.
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q)]
        u2.prc_mp.dom().contains(q) && u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q) && (kill_ctn(u2, d) || u2.prc_mp[q].uppertree_seq.contains(pp))
        implies u2.prc_mp[q].being_killed && u2.prc_mp[q].lock_state == (LockStateU::WriteLocked { writer: d }) by {
        push_contains_implies_contains_or_last(u.prc_mp[par].uppertree_seq, par, q);
    };
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    ctns_shape_same_implies_kc_holds_kept(u, u2, d);
    assert(kill_walk_holds(u2, d));
    assert(kill_holds(u2, d));
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
        u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(u.prc_mp[p].being_killed && kill_on_path(u, d, p));
        push_contains_implies_contains_or_last(u.prc_mp[par].uppertree_seq, par, p);
    };
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    // The process tree without the empty target.
    no_dup_remove_value_implies_removed(u.prc_mp[par].children, tp);
    assert forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u2, p)] u2.prc_mp.dom().contains(p) implies proc_wf_at(u2, p) by {
        proc_wf_at_of(u, p);
        let a = u.prc_mp[p];
        let b = u2.prc_mp[p];
        assert forall|ch: RwLockProcessPtr| #![trigger b.children.contains(ch)] b.children.contains(ch)
            implies u2.prc_mp.dom().contains(ch) && u2.prc_mp[ch].parent == Some(p) && u2.prc_mp[ch].uppertree_seq == b.uppertree_seq.push(p) by {
            assert(a.children.contains(ch));
            if ch == tp { assert(p == par); }
        };
        if b.parent is Some {
            let pr = b.parent->Some_0;
            assert(pr != tp) by { if pr == tp { assert(t.children.contains(p)); } };
            if pr == par { assert(u.prc_mp[par].children.contains(p)); }
        }
        assert forall|q: RwLockProcessPtr| #![trigger b.uppertree_seq.contains(q)] b.uppertree_seq.contains(q) && u2.prc_mp.dom().contains(q)
            implies u2.prc_mp[q].uppertree_seq.len() < b.uppertree_seq.len() by { assert(a.uppertree_seq.contains(q)); };
        assert forall|t2: RwLockThreadPtr| #![trigger b.owned_thrds.contains(t2)] b.owned_thrds.contains(t2)
            implies !(u2.thrd_mp[t2].state is DANGLING) && u2.thrd_mp[t2].owning_prc == p by { assert(a.owned_thrds.contains(t2)); };
    };
    assert(!table_killer(u, d) && !table_killer(u2, d));
    assert(kill_target_table_step(u, u2, d, tp));
}

/// `kill_retire_implies_post` for a process kill.
proof fn kill_retire_in_process_kill_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessRetire, u, u2, d), !kill_ctn(u, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_retire_step); reveal(kernel_u_process_ownership_wf); reveal(kernel_u_cpu_ownership_wf);
    kill_step_pre_implies_kill_holds(u, d);
    let tp = kill_process_target(u, d);
    let pp = kill_own(u, d);
    let t = u.prc_mp[tp];
    let k = kill_killer(u, d);
    let par = t.parent->Some_0;
    assert(u.prc_mp.dom().contains(par) && t.uppertree_seq == u.prc_mp[par].uppertree_seq.push(par));
    proc_wf_at_of(u, par);
    ancestors_acyclic(u, tp, tp);
    ancestors_acyclic(u, par, par);
    push_contains_implies_contains_or_last(u.prc_mp[par].uppertree_seq, par, pp);
    push_contains_implies_contains_or_last(u.prc_mp[par].uppertree_seq, par, par);
    assert(par != tp);
    assert(u.prc_mp[par].being_killed || par == pp);
    assert(u.prc_mp[par].lock_state == (LockStateU::WriteLocked { writer: d }));
    in_kill_implies_killer_at(u, d, par, KillStage::Walk);
    assert(in_kill(u2, d) && kill_walking(u2, d) && kill_process_target(u2, d) == par && kill_process_stage(u2, d) == KillStage::Walk && kill_own(u2, d) == pp);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom().remove(tp));
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u2.prc_mp.dom().contains(p) implies {
        &&& u2.prc_mp[p].lock_state == u.prc_mp[p].lock_state && u2.prc_mp[p].being_killed == u.prc_mp[p].being_killed
        &&& u2.prc_mp[p].uppertree_seq == u.prc_mp[p].uppertree_seq && u2.prc_mp[p].depth == u.prc_mp[p].depth
        &&& u2.prc_mp[p].parent == u.prc_mp[p].parent && u2.prc_mp[p].owned_thrds == u.prc_mp[p].owned_thrds
        &&& u2.prc_mp[p].zombie == u.prc_mp[p].zombie && u2.prc_mp[p].pt == u.prc_mp[p].pt
        &&& u2.prc_mp[p].children == (if p == par { u.prc_mp[p].children.remove_value(tp) } else { u.prc_mp[p].children })
        &&& p != par ==> proc_kview(u2.prc_mp[p]) == proc_kview(ProcessU { quota_4k: u2.prc_mp[p].quota_4k, ..u.prc_mp[p] })
        &&& u2.prc_mp[p].quota_4k != u.prc_mp[p].quota_4k ==> p == u.cpu_arr[d as int].current_prc->Some_0
    } by {};
    assert(u.prc_mp.dom().contains(u.cpu_arr[d as int].current_prc->Some_0)
        && u.prc_mp[u.cpu_arr[d as int].current_prc->Some_0].lock_state == (LockStateU::WriteLocked { writer: d })) by { reveal(kill_process_middle_step_pre); };
    // kill_d_frame: a process another cpu holds is not the parent, so only its subtree set changes.
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d)
        implies u2.prc_mp.dom().contains(p) && proc_kview(u2.prc_mp[p]) == proc_kview(u.prc_mp[p]) by {};
    // The killer's holds at the parent.
    assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q)]
        u2.prc_mp.dom().contains(q) && u2.prc_mp[kill_process_target(u2, d)].uppertree_seq.contains(q) && (kill_ctn(u2, d) || u2.prc_mp[q].uppertree_seq.contains(pp))
        implies u2.prc_mp[q].being_killed && u2.prc_mp[q].lock_state == (LockStateU::WriteLocked { writer: d }) by {
        push_contains_implies_contains_or_last(u.prc_mp[par].uppertree_seq, par, q);
    };
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    assert(kill_walk_holds(u2, d));
    assert(kill_holds(u2, d));
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
        u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(u.prc_mp[p].being_killed && kill_on_path(u, d, p));
        push_contains_implies_contains_or_last(u.prc_mp[par].uppertree_seq, par, p);
    };
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    // The process tree without the empty target.
    no_dup_remove_value_implies_removed(u.prc_mp[par].children, tp);
    assert forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u2, p)] u2.prc_mp.dom().contains(p) implies proc_wf_at(u2, p) by {
        proc_wf_at_of(u, p);
        let a = u.prc_mp[p];
        let b = u2.prc_mp[p];
        assert forall|ch: RwLockProcessPtr| #![trigger b.children.contains(ch)] b.children.contains(ch)
            implies u2.prc_mp.dom().contains(ch) && u2.prc_mp[ch].parent == Some(p) && u2.prc_mp[ch].uppertree_seq == b.uppertree_seq.push(p) by {
            assert(a.children.contains(ch));
            if ch == tp { assert(p == par); }
        };
        if b.parent is Some {
            let pr = b.parent->Some_0;
            assert(pr != tp) by { if pr == tp { assert(t.children.contains(p)); } };
            if pr == par { assert(u.prc_mp[par].children.contains(p)); }
        }
        assert forall|q: RwLockProcessPtr| #![trigger b.uppertree_seq.contains(q)] b.uppertree_seq.contains(q) && u2.prc_mp.dom().contains(q)
            implies u2.prc_mp[q].uppertree_seq.len() < b.uppertree_seq.len() by { assert(a.uppertree_seq.contains(q)); };
        assert forall|t2: RwLockThreadPtr| #![trigger b.owned_thrds.contains(t2)] b.owned_thrds.contains(t2)
            implies !(u2.thrd_mp[t2].state is DANGLING) && u2.thrd_mp[t2].owning_prc == p by { assert(a.owned_thrds.contains(t2)); };
    };
    assert(!table_killer(u, d) && !table_killer(u2, d));
    assert(kill_target_table_step(u, u2, d, tp));
}

proof fn kill_finish_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessFinish, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step);
    reveal(kernel_u_cpu_ownership_wf);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    let cpu = u.cpu_arr[d as int];
    let pp = cpu.current_prc->Some_0;
    let k = cpu.current_thrd->Some_0;
    assert(in_kill(u, d));
    kill_holds_at(u, d);
    assert(kill_process_target(u, d) == pp);
    proc_wf_at_of(u, pp);
    assert(!in_kill(u2, d));
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
        u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d })
        implies in_kill(u2, d) && kill_on_path(u2, d, p) by {
        assert(p != pp);
        assert(u.prc_mp[p].being_killed && kill_on_path(u, d, p));
        ancestors_acyclic(u, p, pp);
    };
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
    assert forall|t2: RwLockThreadPtr| #![trigger u2.thrd_mp[t2]] u2.thrd_mp.dom().contains(t2) implies thread_wf_at(u2.thrd_mp[t2]) by {
        if t2 != k { assert(thread_wf_at(u.thrd_mp[t2])); }
    };
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

proof fn kill_unown_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), labeled_step(StepLabel::KillProcessUnownFunctions, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    reveal(kernel_u_process_pci_functions_released);
    reveal(kill_process_unown_functions_step);
    kill_step_pre_implies_kill_holds(u, d);
    assert(u2.prc_mp.dom() =~= u.prc_mp.dom() && u2.thrd_mp.dom() =~= u.thrd_mp.dom());
    assert(in_kill(u2, d) && kill_process_target(u2, d) == kill_process_target(u, d) && kill_process_stage(u2, d) == kill_process_stage(u, d));
    assert(kill_stage_ok(u2, d));
    assert(u2.ctn_mp.dom() =~= u.ctn_mp.dom());
    assert(ctns_shape_same(u, u2));
    kill_same_target_implies_holds(u, u2, d);
    proc_shapes_same_implies_processes_wf(u, u2);
    assert(tables_kept(u, u2));
}

/// A reclaim label of the kill runs from a middle stage and takes a killed-thread reclaim step.
pub proof fn kill_reclaim_label_implies_reclaim_step(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kill_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures
        kill_process_middle_step_pre(u, d), kernel_u_killed_thread_reclaim_step(u, u2, d),
        kernel_u_killed_thread_reclaim_within_container(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn),
        l is KillProcessDescriptorDropped ==> kernel_u_killed_thread_descriptor_dropped(u, u2, d), l is KillProcessCallerWoken ==> kernel_u_killed_thread_caller_woken(u, u2, d),
        l is KillProcessDeadCallerLocked ==> kernel_u_killed_thread_dead_caller_locked(u, u2, d), l is KillProcessDeadCallerFreed ==> kernel_u_killed_thread_dead_caller_freed(u, u2, d),
        l is KillProcessDanglingReclaimed ==> kernel_u_dangling_thread_reclaimed(u, u2, d),
        l is KillProcessEndpointReleased ==> kernel_u_killed_thread_last_descriptor_released(u, u2, d),
        l is KillProcessDanglingReclaimedToKiller ==> kernel_u_dangling_thread_reclaimed_refunding_killer_process(u, u2, d),
        l is KillProcessEndpointReleasedToKiller ==> kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, u2, d),
{
    reveal(kernel_u_killed_thread_reclaim_within_container);
    match l {
        StepLabel::KillProcessDescriptorDropped => {},
        StepLabel::KillProcessCallerWoken => {},
        StepLabel::KillProcessDeadCallerLocked => {},
        StepLabel::KillProcessDeadCallerFreed => {},
        StepLabel::KillProcessDanglingReclaimed => {},
        StepLabel::KillProcessEndpointReleased => {},
        StepLabel::KillProcessDanglingReclaimedToKiller => {},
        StepLabel::KillProcessEndpointReleasedToKiller => {},
        _ => {},
    }
}

/// A reclaim step of a killer keeps its holds, the thread facts, the process tree, and its victim; it keeps the tables.
proof fn kill_reclaim_implies_post(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), kill_reclaim_label(l), labeled_step(l, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    kill_reclaim_label_implies_reclaim_step(u, u2, l, d);
    reclaim_step_implies_reclaim_frame(u, u2, d);
    kill_reclaim_frame_implies_post(u, u2, d);
}

/// A step of a killer walking processes that has the reclaim frame keeps its holds, the thread facts, the process tree, and
/// its victim; it keeps the tables.
proof fn kill_reclaim_frame_implies_post(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), kill_process_middle_step_pre(u, d), reclaim_frame(u, u2, d), removed_threads_held(u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    kill_step_pre_implies_kill_holds(u, d);
    assert(reclaim_refund_process_held(u, d));
    reclaim_frame_implies_kill_d_frame(u, u2, d);
    reclaim_frame_implies_threads_wf(u, u2, d);
    reclaim_frame_implies_processes_wf(u, u2, d);
    reclaim_frame_implies_kill_holds_kept(u, u2, d);
    ctns_shape_same_implies_own_marks_kept(u, u2, d);
    assert(table_killer(u2, d) == table_killer(u, d));
}

/// Every step of `kill_process` or `kill_container` in the world proves what its killer owes and keeps the tables or changes
/// only the empty target's.
pub proof fn kill_step_implies_own_post(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), kill_world_inv(u), outside_progress_none(u), kc_allowed(u), kill_label(l) || kc_label(l), labeled_step(l, u, u2, d),
    ensures kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    if kc_label(l) { kc_step_implies_own_post(u, u2, l, d); return; }
    if kill_reclaim_label(l) { kill_reclaim_implies_post(u, u2, l, d); return; }
    match l {
        StepLabel::KillProcessEnter { child_index } => kill_enter_implies_post(u, u2, d, child_index),
        StepLabel::KillProcessMarkChild => kill_mark_child_implies_post(u, u2, d),
        StepLabel::KillProcessDangling => kill_dangling_implies_post(u, u2, d),
        StepLabel::KillProcessDanglingCallerWoken => kill_dangling_caller_woken_implies_post(u, u2, d),
        StepLabel::KillProcessDanglingCallerFreed => kill_dangling_caller_freed_implies_post(u, u2, d),
        StepLabel::KillProcessWaitingDescriptorDropped => kill_waiting_implies_post(u, u2, l, d),
        StepLabel::KillProcessWaitingEndpointReleased => kill_waiting_implies_post(u, u2, l, d),
        StepLabel::KillProcessWaitingEndpointReleasedToKiller => kill_waiting_implies_post(u, u2, l, d),
        StepLabel::KillProcessLockDeadCaller => kill_waiting_implies_post(u, u2, l, d),
        StepLabel::KillProcessMarkThread => kill_mark_thread_implies_post(u, u2, d),
        StepLabel::KillProcessDequeueScheduled => kill_dequeue_scheduled_implies_post(u, u2, d),
        StepLabel::KillProcessDequeueEndpoint => kill_dequeue_endpoint_implies_post(u, u2, d),
        StepLabel::KillProcessMarkCpu => kill_mark_cpu_implies_post(u, u2, d),
        StepLabel::KillProcessCpuToIdle => kill_cpu_to_idle_implies_post(u, u2, d),
        StepLabel::KillProcessZombieVictim => kill_zombie_victim_implies_post(u, u2, d),
        StepLabel::KillProcessUnlink => kill_unlink_implies_post(u, u2, d),
        StepLabel::KillProcessLockTable => kill_lock_table_implies_post(u, u2, d),
        StepLabel::KillProcessTableHidden => kill_table_hidden_implies_post(u, u2, d),
        StepLabel::KillProcessTlbCleared => kill_tlb_cleared_implies_post(u, u2, d),
        StepLabel::KillProcessFlushed => kill_flushed_implies_post(u, u2, d),
        StepLabel::KillProcessUnownFunctions => kill_unown_implies_post(u, u2, d),
        StepLabel::KillProcessIommuLeaf => kill_iommu_leaf_implies_post(u, u2, d),
        StepLabel::KillProcessRefund => kill_refund_implies_post(u, u2, d),
        StepLabel::KillProcessQuota => kill_quota_implies_post(u, u2, d),
        StepLabel::KillProcessUnlockTable => kill_unlock_table_implies_post(u, u2, d),
        StepLabel::KillProcessZombify => kill_zombify_implies_post(u, u2, d),
        StepLabel::KillProcessZombieRetire => kill_zombie_retire_implies_post(u, u2, d),
        StepLabel::KillProcessRetire => kill_retire_implies_post(u, u2, d),
        StepLabel::KillProcessFinish => kill_finish_implies_post(u, u2, d),
        _ => {},
    }
}

/// Every step of `kill_process` in the world proves what its killer owes, without the restrictions.
proof fn kill_process_step_implies_own_post(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), outside_progress_none(u), kill_label(l), labeled_step(l, u, u2, d),
    ensures kill_own_post(u, u2, d),
{
    if kill_reclaim_label(l) { kill_reclaim_implies_post(u, u2, l, d); return; }
    match l {
        StepLabel::KillProcessEnter { child_index } => kill_enter_implies_post(u, u2, d, child_index),
        StepLabel::KillProcessMarkChild => kill_mark_child_implies_post(u, u2, d),
        StepLabel::KillProcessDangling => kill_dangling_implies_post(u, u2, d),
        StepLabel::KillProcessDanglingCallerWoken => kill_dangling_caller_woken_implies_post(u, u2, d),
        StepLabel::KillProcessDanglingCallerFreed => kill_dangling_caller_freed_implies_post(u, u2, d),
        StepLabel::KillProcessWaitingDescriptorDropped => kill_waiting_implies_post(u, u2, l, d),
        StepLabel::KillProcessWaitingEndpointReleased => kill_waiting_implies_post(u, u2, l, d),
        StepLabel::KillProcessWaitingEndpointReleasedToKiller => kill_waiting_implies_post(u, u2, l, d),
        StepLabel::KillProcessLockDeadCaller => kill_waiting_implies_post(u, u2, l, d),
        StepLabel::KillProcessMarkThread => kill_mark_thread_implies_post(u, u2, d),
        StepLabel::KillProcessDequeueScheduled => kill_dequeue_scheduled_implies_post(u, u2, d),
        StepLabel::KillProcessDequeueEndpoint => kill_dequeue_endpoint_implies_post(u, u2, d),
        StepLabel::KillProcessMarkCpu => kill_mark_cpu_implies_post(u, u2, d),
        StepLabel::KillProcessCpuToIdle => kill_cpu_to_idle_implies_post(u, u2, d),
        StepLabel::KillProcessZombieVictim => kill_zombie_victim_implies_post(u, u2, d),
        StepLabel::KillProcessUnlink => kill_unlink_implies_post(u, u2, d),
        StepLabel::KillProcessLockTable => kill_lock_table_implies_post(u, u2, d),
        StepLabel::KillProcessTableHidden => kill_table_hidden_implies_post(u, u2, d),
        StepLabel::KillProcessTlbCleared => kill_tlb_cleared_implies_post(u, u2, d),
        StepLabel::KillProcessFlushed => kill_flushed_implies_post(u, u2, d),
        StepLabel::KillProcessUnownFunctions => kill_unown_implies_post(u, u2, d),
        StepLabel::KillProcessIommuLeaf => kill_iommu_leaf_implies_post(u, u2, d),
        StepLabel::KillProcessRefund => kill_refund_implies_post(u, u2, d),
        StepLabel::KillProcessQuota => kill_quota_implies_post(u, u2, d),
        StepLabel::KillProcessUnlockTable => kill_unlock_table_implies_post(u, u2, d),
        StepLabel::KillProcessZombify => kill_zombify_implies_post(u, u2, d),
        StepLabel::KillProcessZombieRetire => kill_zombie_retire_implies_post(u, u2, d),
        StepLabel::KillProcessRetire => kill_retire_implies_post(u, u2, d),
        StepLabel::KillProcessFinish => kill_finish_implies_post(u, u2, d),
        _ => {},
    }
}

/// Every step of `kill_process` or `kill_container` in the world has the kill frame of its cpu.
pub proof fn kill_step_implies_d_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), outside_progress_none(u), kill_label(l) || kc_label(l), labeled_step(l, u, u2, d),
    ensures kill_d_frame(u, u2, d),
{
    if kc_label(l) { kc_step_implies_d_frame(u, u2, l, d); }
    else if kill_reclaim_label(l) {
        kill_reclaim_label_implies_reclaim_step(u, u2, l, d);
        kill_step_pre_implies_kill_holds(u, d);
        assert(reclaim_refund_process_held(u, d));
        reclaim_step_implies_reclaim_frame(u, u2, d);
        reclaim_frame_implies_kill_d_frame(u, u2, d);
    } else { kill_process_step_implies_own_post(u, u2, l, d); }
}

/// A kill step keeps every other cpu and every foreign hold.
pub proof fn kill_step_implies_others_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), outside_progress_none(u), kill_label(l) || kc_label(l), labeled_step(l, u, u2, d),
    ensures others_kept(u, u2, d), foreign_holds_kept(u, u2, d),
{
    kill_step_implies_d_frame(u, u2, l, d);
    kill_d_frame_implies_others_kept(u, u2, d);
}

/// A kill step keeps every other cpu, every foreign hold, and the kill invariants.
pub proof fn kill_step_implies_kill_world_inv_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), kill_world_inv(u), outside_progress_none(u), kc_allowed(u), kill_label(l) || kc_label(l), labeled_step(l, u, u2, d),
    ensures others_kept(u, u2, d), foreign_holds_kept(u, u2, d), kill_world_inv(u2), kill_own_post(u, u2, d), kill_table_post(u, u2, d),
{
    kill_step_implies_own_post(u, u2, l, d);
    kill_d_frame_implies_others_kept(u, u2, d);
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_kill(u2, c) implies kill_holds(u2, c) by {};
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) implies {
        &&& cpu_outside(u2, x) ==> !(u2.cpu_arr[x as int].op is InStep)
        &&& !cpu_outside(u2, x) && u2.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x }) || cur_thread(u2, x).syscall_progress is None
    } by { if x == d && in_kill(u2, d) { assert(kill_holds(u2, d)); } };
    assert forall|y: RwLockContainerPtr| #![trigger u2.ctn_mp[y].being_killed] u2.ctn_mp.dom().contains(y) && u2.ctn_mp[y].being_killed implies {
        let w = u2.ctn_mp[y].lock_state->WriteLocked_writer;
        &&& u2.ctn_mp[y].lock_state is WriteLocked
        &&& in_kill(u2, w)
        &&& kill_ctn(u2, w)
        &&& kc_on_chain(u2, w, y)
    } by {};
}
} // verus!
