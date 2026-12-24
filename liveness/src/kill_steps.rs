//! Round 8: every step of `kill_process` keeps the world invariants. A kill step of `d` touches only objects that are
//! unlocked or that `d` write-holds, besides cpus it sends from running to idle and the subtree sets of the ancestors of a
//! retired process (`kill_d_frame`); its own facts are proved per step.
use vstd::prelude::*;
use crate::*;
use crate::family_new_container::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::fill_quota::*;
use crate::family_kill::*;
use crate::kill_frame::*;
use crate::family_new_process::*;
use crate::family_map_2m::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;

verus! {
pub open spec fn held_by_other(l: LockStateU, d: CpuId) -> bool { l is WriteLocked && l->WriteLocked_writer != d }

/// The cpu `x` of `d`'s running victim becomes write-locked by `d` and marked (the mark step), or idle without a thread,
/// unmarked and released (the cpu-to-idle step).
pub open spec fn victim_cpu_changed(u: KernelU, u2: KernelU, x: CpuId, d: CpuId) -> bool {
    let c = u.cpu_arr[x as int];
    let c2 = u2.cpu_arr[x as int];
    ||| c.lock_state is Unlocked && c2 == (CpuU { lock_state: LockStateU::WriteLocked { writer: d }, being_killed: true, ..c }) && !(c.op is InStep)
    ||| c.lock_state == (LockStateU::WriteLocked { writer: d }) && c2.lock_state is Unlocked && !c2.being_killed && c2.current_thrd is None && c2.current_prc is None
        && !(c2.op is InStep)
}

/// Every thread of `tp` runs on and is write-held by a cpu that holds no page table, so no cpu holding page tables works on,
/// shares from, or shares into the page table of `tp` through a thread of it.
pub open spec fn table_unworked(u: KernelU, tp: RwLockProcessPtr) -> bool {
    forall|t: RwLockThreadPtr| #![trigger u.prc_mp[tp].owned_thrds.contains(t)] u.prc_mp[tp].owned_thrds.contains(t) ==> {
        let w = u.thrd_mp[t].lock_state->WriteLocked_writer;
        &&& u.thrd_mp[t].lock_state is WriteLocked
        &&& u.thrd_mp[t].state == (ThreadState::RUNNING { cpu_id: w })
        &&& !table_op(u, w) && !table_sharer(u, w)
    }
}

/// A process but for its subtree set.
pub open spec fn proc_kview(p: ProcessU) -> ProcessU { ProcessU { subtree_set: Set::empty(), ..p } }

/// What a kill step of `d` leaves alone: no process appears, ancestors, depths, and parents stay, a marked process not held
/// by `d` stays marked and held, objects other cpus hold stay, container and endpoint locks stay, and every cpu but `d` stays,
/// or is an unlocked cpu outside a kernel step, or is the cpu of `d`'s running victim, which `d` write-locks and marks or
/// forces to idle, unmarked and released; a zombie stays a zombie or becomes killed, and a killed thread stays killed or, when
/// `d` write-holds it, is removed (a killed-thread reclaim step).
pub open spec fn kill_d_frame(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& u2.prc_mp.dom().subset_of(u.prc_mp.dom())
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u2.prc_mp.dom().contains(p) ==> {
        &&& u2.prc_mp[p].uppertree_seq == u.prc_mp[p].uppertree_seq && u2.prc_mp[p].depth == u.prc_mp[p].depth
        &&& u2.prc_mp[p].owning_ctn == u.prc_mp[p].owning_ctn
        &&& u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d })
            ==> u.prc_mp[p].being_killed && u2.prc_mp[p].lock_state == u.prc_mp[p].lock_state
    }
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) && held_by_other(u.prc_mp[p].lock_state, d)
        ==> u2.prc_mp.dom().contains(p) && proc_kview(u2.prc_mp[p]) == proc_kview(u.prc_mp[p])
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && held_by_other(u.thrd_mp[t].lock_state, d)
        ==> u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t] == u.thrd_mp[t]
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is RUNNING
        && (index_valid(NUM_CPUS, d) ==> Some(t) != u.cpu_arr[d as int].current_thrd)
        ==> u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].syscall_progress == u.thrd_mp[t].syscall_progress
            && (u2.thrd_mp[t].lock_state == u.thrd_mp[t].lock_state || u2.thrd_mp[t].lock_state is Unlocked || u2.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: d }))
    &&& forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && (u.thrd_mp[t].state is ZOMBIE || u.thrd_mp[t].state is KILLED)
        ==> u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc && u2.thrd_mp[t].state is KILLED
            || u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc && u.thrd_mp[t].state is ZOMBIE && u2.thrd_mp[t].state is ZOMBIE
            || !u2.thrd_mp.dom().contains(t) && u.thrd_mp[t].state is KILLED && u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: d })
    &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c)
        ==> (held_by_other(u.ctn_mp[c].lock_state, d) ==> u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state)
        && (held_by_other(u.ctn_mp[c].cpu_set_lock, d) ==> u2.ctn_mp[c].cpu_set_lock == u.ctn_mp[c].cpu_set_lock)
    &&& forall|e: RwLockEndpointPtr| #![trigger u2.edp_mp[e]] u.edp_mp.dom().contains(e) && held_by_other(u.edp_mp[e].lock_state, d)
        ==> u2.edp_mp.dom().contains(e) && u2.edp_mp[e].lock_state == u.edp_mp[e].lock_state
    &&& containers_kept(u, u2, d)
    &&& u2.ctn_mp.dom().subset_of(u.ctn_mp.dom())
    &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c].being_killed] u2.ctn_mp.dom().contains(c) && u2.ctn_mp[c].being_killed
        && !(in_kill(u2, d) && kill_ctn(u2, d)) ==> u.ctn_mp[c].being_killed
    &&& forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c].being_killed] u2.ctn_mp.dom().contains(c) && u2.ctn_mp[c].being_killed
        && u2.ctn_mp[c].lock_state != (LockStateU::WriteLocked { writer: d }) ==> u.ctn_mp[c].being_killed && u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
    &&& forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        ==> u2.cpu_arr[x as int] == u.cpu_arr[x as int] || cpu_outside(u, x) && cpu_outside(u2, x) && !(u2.cpu_arr[x as int].op is InStep)
            || victim_cpu_of(u, x, d) && victim_cpu_changed(u, u2, x, d)
    &&& u2.kernel_l4_end == u.kernel_l4_end
}

/// What a kill step of `d` proves of `d` itself: its frame, its holds and marks, the thread and process facts, and its
/// cpu's mode.
pub open spec fn kill_own_post(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& kill_d_frame(u, u2, d)
    &&& in_kill(u2, d) ==> kill_holds(u2, d)
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
        u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d })
            ==> in_kill(u2, d) && kill_on_path(u2, d, p)
    &&& forall|x: RwLockContainerPtr| #![trigger u2.ctn_mp[x].being_killed]
        u2.ctn_mp.dom().contains(x) && u2.ctn_mp[x].being_killed && u2.ctn_mp[x].lock_state == (LockStateU::WriteLocked { writer: d })
            ==> in_kill(u2, d) && kill_ctn(u2, d) && kc_on_chain(u2, d, x)
    &&& threads_wf(u2)
    &&& processes_wf(u2)
    &&& cpu_outside(u2, d) ==> !(u2.cpu_arr[d as int].op is InStep)
    &&& !cpu_outside(u2, d) ==> in_kill(u2, d)
    &&& op_in_step_kept(u, u2, d)
    &&& cpu_outside(u, d) || in_kill(u, d) || held_idle(u, d)
}

/// A kill step that changes only the tables of the empty target `tp`, which no cpu maps or unmaps in.
pub open spec fn kill_target_table_step(u: KernelU, u2: KernelU, d: CpuId, tp: RwLockProcessPtr) -> bool {
    &&& u.prc_mp.dom().contains(tp) && (u.prc_mp[tp].owned_thrds.len() == 0 || table_unworked(u, tp))
    &&& u.prc_mp[tp].lock_state == (LockStateU::WriteLocked { writer: d })
    &&& u2.prc_mp.dom().subset_of(u.prc_mp.dom())
    &&& forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] p != tp && u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && table_view(u2, p) == table_view(u, p)
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] p != tp && u.prc_mp.dom().contains(p) ==> table_maps(u2, p) == table_maps(u, p)
    &&& table_present(u2, tp) ==> {
        &&& table_present(u, tp)
        &&& table_windows(u2, tp).dom().subset_of(table_windows(u, tp).dom())
        &&& forall|w: WindowVa| #![trigger table_windows(u2, tp)[w]] table_windows(u2, tp).dom().contains(w) ==> table_windows(u2, tp)[w] == table_windows(u, tp)[w]
        &&& !(table_lock(u2, tp) is ReadLocked)
        &&& table_lock(u2, tp) is WriteLocked ==> table_killer(u2, table_lock(u2, tp)->WriteLocked_writer) && table_killer_proc(u2, table_lock(u2, tp)->WriteLocked_writer) == tp
    }
    &&& table_killer(u, d) ==> table_killer_proc(u, d) == tp
    &&& table_killer(u2, d) ==> table_killer_proc(u2, d) == tp
}

/// The tables after a kill step: kept, with `d` reclaiming the same table or none, or changed only at the empty target.
pub open spec fn kill_table_post(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    ||| tables_kept(u, u2) && table_killer(u2, d) == table_killer(u, d) && (table_killer(u, d) ==> table_killer_proc(u2, d) == table_killer_proc(u, d))
    ||| kill_target_table_step(u, u2, d, kill_process_target(u, d))
}

/// No duplicate is left by removing a value, which then is gone, and every other element stays.
pub proof fn no_dup_remove_value_implies_removed<A>(s: Seq<A>, v: A)
    requires s.no_duplicates(),
    ensures
        s.remove_value(v).no_duplicates(), !s.remove_value(v).contains(v),
        forall|t: A| #![trigger s.remove_value(v).contains(t)] s.remove_value(v).contains(t) ==> s.contains(t),
        forall|t: A| #![trigger s.contains(t)] s.contains(t) && t != v ==> s.remove_value(v).contains(t),
{
    s.index_of_first_ensures(v);
    match s.index_of_first(v) {
        Some(i) => {
            let r = s.remove(i);
            assert(r.len() == s.len() - 1);
            assert forall|j: int| 0 <= j < r.len() implies r[j] == (if j < i { s[j] } else { s[j + 1] }) by {};
            assert forall|j: int, k: int| 0 <= j < r.len() && 0 <= k < r.len() && j != k implies r[j] != r[k] by {
                let jj = if j < i { j } else { j + 1 };
                let kk = if k < i { k } else { k + 1 };
                assert(s[jj] != s[kk]);
            };
            assert forall|t: A| #![trigger r.contains(t)] r.contains(t) implies s.contains(t) && t != v by {
                let j = choose|j: int| 0 <= j < r.len() && r[j] == t;
                let jj = if j < i { j } else { j + 1 };
                assert(s[jj] == t);
                assert(jj != i);
            };
            assert forall|t: A| #![trigger s.contains(t)] s.contains(t) && t != v implies r.contains(t) by {
                let j = choose|j: int| 0 <= j < s.len() && s[j] == t;
                assert(j != i);
                let jj = if j < i { j } else { j - 1 };
                assert(r[jj] == t);
            };
        },
        None => {},
    }
}

/// A cpu holding page tables other than `d` works on, shares from, and shares into no process that `d` write-holds and
/// whose threads, if any, run on cpus holding no table: the thread it runs or names in that process would be one of them,
/// and a child it creates is write-held by it.
pub proof fn table_holder_implies_not_unworked_proc(u: KernelU, d: CpuId, c: CpuId, tp: RwLockProcessPtr)
    requires
        kernel_u_ownership_wf(u), pagetable_locks_consistent(u), sharer_children_held(u), table_op(u, c) || table_sharer(u, c), c != d,
        u.prc_mp[tp].owned_thrds.len() == 0 || table_unworked(u, tp), u.prc_mp[tp].lock_state == (LockStateU::WriteLocked { writer: d }),
    ensures table_proc(u, c) != tp, sharer_child(u, c) != Some(tp),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf);
    let tc = u.cpu_arr[c as int].current_thrd->Some_0;
    assert(u.thrd_mp.dom().contains(tc) && u.thrd_mp[tc].state == (ThreadState::RUNNING { cpu_id: c }));
    if table_op(u, c) { assert(table_op_holds_locks(u, c)); }
    if table_sharer(u, c) { assert(sharer_holds_tables(u, c)); }
    let f = cur_thread(u, c).caller->Some_0;
    let peer = ipc_pages_peer(u, c);
    assert(u.prc_mp[u.thrd_mp[tc].owning_prc].owned_thrds.contains(tc));
    if table_op(u, c) && table_progress(u, c) is UnmapCaller4k || pager_sharer(u, c) { assert(u.prc_mp[u.thrd_mp[f].owning_prc].owned_thrds.contains(f)); }
    if ipc_pages_tables_holder(u, c) { assert(u.prc_mp[u.thrd_mp[peer].owning_prc].owned_thrds.contains(peer)); }
}

/// The cpu of `d`'s running victim, write-locked after the step, keeps that victim, whose progress the step keeps.
pub proof fn victim_cpu_changed_implies_no_progress(u: KernelU, u2: KernelU, x: CpuId, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_d_frame(u, u2, d), index_valid(NUM_CPUS, x), x != d, victim_cpu_of(u, x, d),
    ensures
        !cpu_outside(u2, x) ==> u2.cpu_arr[x as int].current_thrd == u.cpu_arr[x as int].current_thrd
            && cur_thread(u2, x).syscall_progress is None && u2.thrd_mp.dom().contains(u.cpu_arr[x as int].current_thrd->Some_0),
        !in_kill(u2, x),
        u2.cpu_arr[x as int] != u.cpu_arr[x as int] && !cpu_outside(u, x) ==> victim_cpu_step(u, u2, x, d),
        u2.cpu_arr[x as int] != u.cpu_arr[x as int] && !cpu_outside(u2, x) ==> victim_cpu_step(u, u2, x, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let t = u.cpu_arr[x as int].current_thrd->Some_0;
    assert(u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state == (ThreadState::RUNNING { cpu_id: x }));
    if index_valid(NUM_CPUS, d) && u.cpu_arr[d as int].current_thrd == Some(t) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); }
    assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int] || cpu_outside(u, x) && cpu_outside(u2, x) && !(u2.cpu_arr[x as int].op is InStep)
        || victim_cpu_of(u, x, d) && victim_cpu_changed(u, u2, x, d));
}

/// The kill frame of `d` keeps every other cpu, every foreign hold, and every other killer's holds and marks.
pub proof fn kill_d_frame_implies_others_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), kill_d_frame(u, u2, d),
    ensures
        others_kept(u, u2, d), foreign_holds_kept(u, u2, d),
        forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] x != d && in_kill(u2, x) ==> kill_holds(u2, x),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
            u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d }) ==> {
                let w = u2.prc_mp[p].lock_state->WriteLocked_writer;
                &&& u2.prc_mp[p].lock_state is WriteLocked
                &&& in_kill(u2, w)
                &&& kill_on_path(u2, w, p)
            },
        forall|y: RwLockContainerPtr| #![trigger u2.ctn_mp[y].being_killed]
            u2.ctn_mp.dom().contains(y) && u2.ctn_mp[y].being_killed && u2.ctn_mp[y].lock_state != (LockStateU::WriteLocked { writer: d }) ==> {
                let w = u2.ctn_mp[y].lock_state->WriteLocked_writer;
                &&& u2.ctn_mp[y].lock_state is WriteLocked
                &&& in_kill(u2, w)
                &&& kill_ctn(u2, w)
                &&& kc_on_chain(u2, w, y)
            },
        forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d ==> {
            &&& cpu_outside(u2, x) ==> !(u2.cpu_arr[x as int].op is InStep)
            &&& !cpu_outside(u2, x) && u2.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x }) || cur_thread(u2, x).syscall_progress is None
        },
{
    reveal(kernel_u_cpu_ownership_wf);
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d && !victim_cpu_step(u, u2, x, d) implies cpu_kept(u, u2, x) by {
        if victim_cpu_of(u, x, d) { victim_cpu_changed_implies_no_progress(u, u2, x, d); }
        assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int] || cpu_outside(u, x) && cpu_outside(u2, x));
        if u2.cpu_arr[x as int] == u.cpu_arr[x as int] && !cpu_outside(u, x) && u.cpu_arr[x as int].current_thrd is Some {
            let t = u.cpu_arr[x as int].current_thrd->Some_0;
            assert(u.thrd_mp.dom().contains(t));
            assert(u.thrd_mp[t].state == (ThreadState::RUNNING { cpu_id: x }));
            if index_valid(NUM_CPUS, d) && u.cpu_arr[d as int].current_thrd == Some(t) { assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]); }
            if cur_thread(u, x).syscall_progress is Some || cur_thread(u, x).lock_state == (LockStateU::WriteLocked { writer: x }) {
                assert(held_by_other(u.thrd_mp[t].lock_state, d));
            }
        }
    };
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d implies {
        &&& cpu_outside(u2, x) ==> !(u2.cpu_arr[x as int].op is InStep)
        &&& !cpu_outside(u2, x) && u2.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x }) || cur_thread(u2, x).syscall_progress is None
    } by {
        if victim_cpu_of(u, x, d) { victim_cpu_changed_implies_no_progress(u, u2, x, d); }
        if !victim_cpu_step(u, u2, x, d) { assert(cpu_kept(u, u2, x)); }
        assert(u.cpu_arr[x as int] == u.cpu_arr[x as int]);
    };
    assert(foreign_holds_kept(u, u2, d));
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] x != d && in_kill(u2, x) implies kill_holds(u2, x) by {
        if victim_cpu_of(u, x, d) { victim_cpu_changed_implies_no_progress(u, u2, x, d); }
        assert(!victim_cpu_step(u, u2, x, d));
        assert(cpu_kept(u, u2, x));
        assert(in_kill(u, x));
        kill_holds_at(u, x);
        let pp = kill_own(u, x);
        assert(cur_thread(u2, x) == cur_thread(u, x));
        assert(kill_own(u2, x) == pp);
        assert(held_by_other(u.prc_mp[pp].lock_state, d));
        assert(proc_kview(u2.prc_mp[pp]) == proc_kview(u.prc_mp[pp]));
        if kill_ctn(u, x) { foreign_frames_implies_kc_holds_kept(u, u2, d, x); }
        if kill_walking(u, x) {
            let tp = kill_process_target(u, x);
            let st = kill_process_stage(u, x);
            assert(kill_process_target(u2, x) == tp && kill_process_stage(u2, x) == st);
            assert(held_by_other(u.prc_mp[tp].lock_state, d));
            assert(proc_kview(u2.prc_mp[tp]) == proc_kview(u.prc_mp[tp]));
            assert forall|q: RwLockProcessPtr| #![trigger u2.prc_mp[kill_process_target(u2, x)].uppertree_seq.contains(q)]
                u2.prc_mp.dom().contains(q) && u2.prc_mp[kill_process_target(u2, x)].uppertree_seq.contains(q) && (kill_ctn(u2, x) || u2.prc_mp[q].uppertree_seq.contains(pp))
                implies u2.prc_mp[q].being_killed && u2.prc_mp[q].lock_state == (LockStateU::WriteLocked { writer: x }) by {
                assert(u.prc_mp[tp].uppertree_seq.contains(q));
                assert(kill_ctn(u, x) || u.prc_mp[q].uppertree_seq.contains(pp));
                assert(held_by_other(u.prc_mp[q].lock_state, d));
                assert(proc_kview(u2.prc_mp[q]) == proc_kview(u.prc_mp[q]));
            };
            if st is Thread {
                let v = st->Thread_thrd_ptr;
                assert(held_by_other(u.thrd_mp[v].lock_state, d));
            }
            assert(kill_walk_holds(u2, x));
        }
    };
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p].being_killed]
        u2.prc_mp.dom().contains(p) && u2.prc_mp[p].being_killed && u2.prc_mp[p].lock_state != (LockStateU::WriteLocked { writer: d }) implies {
            let w = u2.prc_mp[p].lock_state->WriteLocked_writer;
            &&& u2.prc_mp[p].lock_state is WriteLocked
            &&& in_kill(u2, w)
            &&& kill_on_path(u2, w, p)
        } by {
        assert(u.prc_mp[p].being_killed);
        let w = u.prc_mp[p].lock_state->WriteLocked_writer;
        assert(in_kill(u, w) && w != d);
        assert(cpu_kept(u, u2, w));
        assert(cur_thread(u2, w) == cur_thread(u, w));
        kill_holds_at(u, w);
        let tw = kill_process_target(u, w);
        assert(held_by_other(u.prc_mp[tw].lock_state, d));
        assert(proc_kview(u2.prc_mp[tw]) == proc_kview(u.prc_mp[tw]));
    };
    assert forall|y: RwLockContainerPtr| #![trigger u2.ctn_mp[y].being_killed]
        u2.ctn_mp.dom().contains(y) && u2.ctn_mp[y].being_killed && u2.ctn_mp[y].lock_state != (LockStateU::WriteLocked { writer: d }) implies {
            let w = u2.ctn_mp[y].lock_state->WriteLocked_writer;
            &&& u2.ctn_mp[y].lock_state is WriteLocked
            &&& in_kill(u2, w)
            &&& kill_ctn(u2, w)
            &&& kc_on_chain(u2, w, y)
        } by {
        assert(u.ctn_mp[y].being_killed);
        let w = u.ctn_mp[y].lock_state->WriteLocked_writer;
        assert(in_kill(u, w) && kill_ctn(u, w) && w != d);
        assert(cpu_kept(u, u2, w));
        assert(cur_thread(u2, w) == cur_thread(u, w));
        kill_holds_at(u, w);
        foreign_frames_implies_kc_holds_kept(u, u2, d, w);
        held_ctns_same_implies_kc_chain_ok_kept(u, u2, w);
    };
}

/// A step with the kill frame of a cpu outside every kill, before and after, keeps every marked container held as
/// `killed_ctns_held` says.
pub proof fn kill_d_frame_outside_kill_implies_killed_ctns_held(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), kill_d_frame(u, u2, d), !in_kill(u, d), !in_kill(u2, d),
    ensures killed_ctns_held(u2),
{
    kill_d_frame_implies_others_kept(u, u2, d);
    assert forall|y: RwLockContainerPtr| #![trigger u2.ctn_mp[y].being_killed] u2.ctn_mp.dom().contains(y) && u2.ctn_mp[y].being_killed implies {
        let w = u2.ctn_mp[y].lock_state->WriteLocked_writer;
        &&& u2.ctn_mp[y].lock_state is WriteLocked
        &&& in_kill(u2, w)
        &&& kill_ctn(u2, w)
        &&& kc_on_chain(u2, w, y)
    } by {
        if u2.ctn_mp[y].lock_state == (LockStateU::WriteLocked { writer: d }) {
            assert(u.ctn_mp[y].being_killed);
            let w = u.ctn_mp[y].lock_state->WriteLocked_writer;
            assert(in_kill(u, w));
            assert(w != d);
            assert(held_by_other(u.ctn_mp[y].lock_state, d));
        }
    };
}

/// A kill step that changes only the empty target's tables keeps pagetable lock consistency, VA progress, and both fill
/// quotas.
pub proof fn kill_target_table_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, d: CpuId, tp: RwLockProcessPtr)
    requires
        new_container_locks_held(u),
        kernel_u_ownership_wf(u), pagetable_locks_consistent(u), table_ops_vas(u), fill_quota(u), fill_quota_2m(u), new_process_locks_held(u), others_kept(u, u2, d),
        kill_d_frame(u, u2, d), !table_op(u, d), !table_op(u2, d), !table_sharer(u, d), !table_sharer(u2, d), sharer_children_held(u),
        kill_target_table_step(u, u2, d, tp),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
{
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        if p != tp {
            assert(table_view(u2, p) == table_view(u, p));
            assert(table_locks_held_by_ops_at(u, p));
            let lk = table_lock(u, p);
            if lk is WriteLocked && lk->WriteLocked_writer != d { assert(other_cpu_unchanged(u, u2, lk->WriteLocked_writer)); }
            assert forall|x: CpuId| #![trigger table_lock(u2, p).readers().contains(x)] table_lock(u2, p).readers().contains(x)
                implies reader_ok(u2, p, x) by {
                assert(table_lock(u, p).readers().contains(x));
                assert(other_cpu_unchanged(u, u2, x));
            };
            assert forall|w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)] table_windows(u2, p).dom().contains(w) implies window_held_by_op(u2, p, w) by {
                assert(table_windows(u, p).dom().contains(w) && window_held_by_op(u, p, w));
                let x = table_windows(u, p)[w]->WriteLocked_writer;
                if table_windows(u, p)[w] is WriteLocked { assert(other_cpu_unchanged(u, u2, x)); }
            };
        } else {
            assert(table_locks_held_by_ops_at(u, tp));
            assert forall|w: WindowVa| #![trigger table_windows(u2, tp).dom().contains(w)] table_windows(u2, tp).dom().contains(w) implies window_held_by_op(u2, tp, w) by {
                assert(table_windows(u, tp).dom().contains(w) && window_held_by_op(u, tp, w));
                assert(table_windows(u2, tp)[w] == table_windows(u, tp)[w]);
                if table_windows(u, tp)[w] is WriteLocked {
                    let h = table_windows(u, tp)[w]->WriteLocked_writer;
                    if table_op(u, h) || table_sharer(u, h) { table_holder_implies_not_unworked_proc(u, d, h, tp); }
                }
            };
        }
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) && table_op_vas(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c) && cpu_kept(u, u2, c));
        assert(table_op(u, c) && table_op_holds_locks(u, c) && table_op_shape(u, c) && table_op_vas(u, c));
        assert(cur_thread(u2, c) == cur_thread(u, c));
        let p = table_proc(u, c);
        table_holder_implies_not_unworked_proc(u, d, c, tp);
        assert(table_view(u2, p) == table_view(u, p));
        assert(table_maps(u2, p) == table_maps(u, p));
        assert(op_holds_range_windows(u2, c));
    };
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_holds_tables(u2, c) && sharer_vas(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c) && cpu_kept(u, u2, c));
        assert(table_sharer(u, c) && sharer_holds_tables(u, c) && sharer_vas(u, c));
        assert(cur_thread(u2, c) == cur_thread(u, c));
        let p = table_proc(u, c);
        table_holder_implies_not_unworked_proc(u, d, c, tp);
        assert(table_view(u2, p) == table_view(u, p));
        assert(table_maps(u2, p) == table_maps(u, p));
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            assert(table_view(u2, ch) == table_view(u, ch));
            assert(table_maps(u2, ch) == table_maps(u, ch));
        }
        assert(op_holds_range_windows(u2, c));
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_at(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c) && cpu_kept(u, u2, c));
        assert(table_op(u, c));
        fill_quota_implies_fill_quota_at(u, c);
        table_holder_implies_not_unworked_proc(u, d, c, tp);
        assert(table_view(u2, table_proc(u, c)) == table_view(u, table_proc(u, c)));
    };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_2m_at(u2, c) by {
        assert(other_cpu_unchanged(u, u2, c) && cpu_kept(u, u2, c));
        assert(table_op(u, c) && fill_quota_2m_at(u, c));
        table_holder_implies_not_unworked_proc(u, d, c, tp);
        assert(table_view(u2, table_proc(u, c)) == table_view(u, table_proc(u, c)));
    };
}

/// Processes whose shape stays keep the process tree well formed, given that no thread becomes dangling.
pub proof fn proc_shapes_same_implies_processes_wf(u: KernelU, u2: KernelU)
    requires
        kernel_u_ownership_wf(u), processes_wf(u), u2.prc_mp.dom() == u.prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> {
            &&& u2.prc_mp[p].parent == u.prc_mp[p].parent && u2.prc_mp[p].children == u.prc_mp[p].children
            &&& u2.prc_mp[p].uppertree_seq == u.prc_mp[p].uppertree_seq && u2.prc_mp[p].depth == u.prc_mp[p].depth
            &&& u2.prc_mp[p].owned_thrds == u.prc_mp[p].owned_thrds
            &&& !u2.prc_mp[p].zombie ==> u2.prc_mp[p].zombie == u.prc_mp[p].zombie && (u2.prc_mp[p].pt is Some) == (u.prc_mp[p].pt is Some)
            &&& u2.prc_mp[p].zombie && !u.prc_mp[p].zombie ==> u2.prc_mp[p].owned_thrds.len() == 0
        },
        forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u.thrd_mp.dom().contains(t) && !(u.thrd_mp[t].state is DANGLING)
            ==> u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc && !(u2.thrd_mp[t].state is DANGLING),
    ensures processes_wf(u2),
{
    reveal(kernel_u_process_threads_wf);
    assert forall|p: RwLockProcessPtr| #![trigger proc_wf_at(u2, p)] u2.prc_mp.dom().contains(p) implies proc_wf_at(u2, p) by {
        proc_wf_at_of(u, p);
        let b = u2.prc_mp[p];
        assert forall|ch: RwLockProcessPtr| #![trigger b.children.contains(ch)] b.children.contains(ch)
            implies u2.prc_mp.dom().contains(ch) && u2.prc_mp[ch].parent == Some(p) && u2.prc_mp[ch].uppertree_seq == b.uppertree_seq.push(p) by {
            assert(u.prc_mp[p].children.contains(ch));
        };
        assert forall|q: RwLockProcessPtr| #![trigger b.uppertree_seq.contains(q)] b.uppertree_seq.contains(q) && u2.prc_mp.dom().contains(q)
            implies u2.prc_mp[q].uppertree_seq.len() < b.uppertree_seq.len() by { assert(u.prc_mp[p].uppertree_seq.contains(q)); };
        assert forall|t: RwLockThreadPtr| #![trigger b.owned_thrds.contains(t)] b.owned_thrds.contains(t)
            implies !(u2.thrd_mp[t].state is DANGLING) && u2.thrd_mp[t].owning_prc == p by {
            assert(u.prc_mp[p].owned_thrds.contains(t));
            assert(u.thrd_mp.dom().contains(t) && u.thrd_mp[t].owning_prc == p);
        };
    };
}
} // verus!
