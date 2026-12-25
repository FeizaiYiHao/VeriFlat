//! Round 5: what one step of cpu `d` leaves alone, stated once for every family of the world. A family proves these
//! frames for its own labels; `world` combines them into the invariants of the whole world.
use vstd::prelude::*;
use crate::*;
use crate::family_new_container::*;
use crate::pagetable_locks::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::family_new_process::*;

verus! {
/// Cpu `x` keeps its entry, the syscall progress of its running thread, and, when that thread records progress or `x`
/// write-holds it, the whole thread, unless `x` is write-locked on neither side; every cpu inside a syscall is
/// write-locked and holds its thread, so this keeps every cpu inside. A cpu in its offline-check window holds no thread,
/// which other cpus may lock and mark. The cpu of a killer's running victim, which the killer write-holds, is kept by every
/// step but its killer's mark and cpu-to-idle steps (`others_kept`) and its own environment events (`victim_env_frame`).
pub open spec fn cpu_kept(u: KernelU, u2: KernelU, x: CpuId) -> bool {
    (u.cpu_arr[x as int].lock_state is WriteLocked || u2.cpu_arr[x as int].lock_state is WriteLocked) ==> {
        &&& u2.cpu_arr[x as int] == u.cpu_arr[x as int]
        &&& u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x).syscall_progress == cur_thread(u, x).syscall_progress
        &&& u.cpu_arr[x as int].current_thrd is Some && (cur_thread(u, x).syscall_progress is Some || cur_thread(u, x).lock_state == (LockStateU::WriteLocked { writer: x }))
            ==> cur_thread(u2, x) == cur_thread(u, x)
        &&& u.cpu_arr[x as int].current_thrd is Some && cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x })
            ==> cur_thread(u, x).lock_state == (LockStateU::WriteLocked { writer: x })
    }
}

/// `c` is write-locked but holds no running thread: between the hold step of `cpu_offline_check` and its release or offline
/// step, and while a killer write-holds the cpu of its running victim (`cpu_held_victim`).
pub open spec fn cpu_unbound(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is None || cur_thread(u, c).lock_state != (LockStateU::WriteLocked { writer: c })
}

/// Cpu `x` does not write-hold itself and runs a thread that `d` write-holds and that records no syscall progress: before a
/// kill step of `d`, the cpu of its running victim, which the mark and cpu-to-idle steps change.
pub open spec fn victim_cpu_of(u: KernelU, x: CpuId, d: CpuId) -> bool {
    &&& u.cpu_arr[x as int].lock_state != (LockStateU::WriteLocked { writer: x })
    &&& u.cpu_arr[x as int].current_thrd is Some
    &&& cur_thread(u, x).lock_state == (LockStateU::WriteLocked { writer: d })
    &&& cur_thread(u, x).syscall_progress is None
}

/// The step of `d` changes the cpu `x` of its running victim: `x` is a victim cpu of `d` before, does not write-hold itself
/// after, and runs no thread or a thread without progress after.
pub open spec fn victim_cpu_step(u: KernelU, u2: KernelU, x: CpuId, d: CpuId) -> bool {
    &&& victim_cpu_of(u, x, d)
    &&& u2.cpu_arr[x as int].lock_state != (LockStateU::WriteLocked { writer: x })
    &&& u2.cpu_arr[x as int].current_thrd is None || cur_thread(u2, x).syscall_progress is None
}

/// Every cpu but `d` and the cpu of a running victim of `d` that the step changes is kept.
pub open spec fn others_kept(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d && !victim_cpu_step(u, u2, x, d) ==> cpu_kept(u, u2, x)
}

/// `c` is write-locked by another cpu, runs a thread that records no syscall progress, and runs outside a kernel step: the
/// cpu of a killer's running victim between the kill's mark and cpu-to-idle steps, inside no syscall.
pub open spec fn cpu_held_victim(u: KernelU, c: CpuId) -> bool {
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].lock_state->WriteLocked_writer != c
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is None
    &&& !(u.cpu_arr[c as int].op is InStep)
}

/// `c` is not write-locked, so it is inside no syscall.
pub open spec fn cpu_outside(u: KernelU, c: CpuId) -> bool { !(u.cpu_arr[c as int].lock_state is WriteLocked) }

/// A container, process, or endpoint that a cpu other than `d` write-holds keeps its lock.
pub open spec fn foreign_holds_kept(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& forall|ctn: RwLockContainerPtr| #![trigger u2.ctn_mp[ctn]] u.ctn_mp.dom().contains(ctn) && u.ctn_mp[ctn].lock_state is WriteLocked
        && u.ctn_mp[ctn].lock_state->WriteLocked_writer != d ==> u2.ctn_mp[ctn].lock_state == u.ctn_mp[ctn].lock_state
    &&& forall|prc: RwLockProcessPtr| #![trigger u2.prc_mp[prc]] u.prc_mp.dom().contains(prc) && u.prc_mp[prc].lock_state is WriteLocked
        && u.prc_mp[prc].lock_state->WriteLocked_writer != d ==> u2.prc_mp[prc].lock_state == u.prc_mp[prc].lock_state
    &&& forall|ep: RwLockEndpointPtr| #![trigger u2.edp_mp[ep]] u.edp_mp.dom().contains(ep) && u.edp_mp[ep].lock_state is WriteLocked
        && u.edp_mp[ep].lock_state->WriteLocked_writer != d ==> u2.edp_mp[ep].lock_state == u.edp_mp[ep].lock_state
    &&& forall|ctn: RwLockContainerPtr| #![trigger u2.ctn_mp[ctn]] u.ctn_mp.dom().contains(ctn) && u.ctn_mp[ctn].cpu_set_lock is WriteLocked
        && u.ctn_mp[ctn].cpu_set_lock->WriteLocked_writer != d ==> u2.ctn_mp[ctn].cpu_set_lock == u.ctn_mp[ctn].cpu_set_lock
}

/// The step changes no container, process, or endpoint lock, no free PCID, and no write-held cpu set lock.
pub open spec fn object_locks_same(u: KernelU, u2: KernelU) -> bool {
    &&& forall|ctn: RwLockContainerPtr| #![trigger u2.ctn_mp[ctn]] u.ctn_mp.dom().contains(ctn) ==> u2.ctn_mp[ctn].lock_state == u.ctn_mp[ctn].lock_state
        && u2.ctn_mp[ctn].free_pcids == u.ctn_mp[ctn].free_pcids
        && (u.ctn_mp[ctn].cpu_set_lock is WriteLocked ==> u2.ctn_mp[ctn].cpu_set_lock == u.ctn_mp[ctn].cpu_set_lock)
    &&& forall|prc: RwLockProcessPtr| #![trigger u2.prc_mp[prc]] u.prc_mp.dom().contains(prc) ==> u2.prc_mp[prc].lock_state == u.prc_mp[prc].lock_state
    &&& forall|ep: RwLockEndpointPtr| #![trigger u2.edp_mp[ep]] u.edp_mp.dom().contains(ep) ==> u2.edp_mp[ep].lock_state == u.edp_mp[ep].lock_state
}

/// The step changes no pagetable lock, window lock, 4K, 2M or 1G mapping, or IOMMU 4K mapping, and creates or removes no
/// pagetable.
pub open spec fn tables_kept(u: KernelU, u2: KernelU) -> bool {
    &&& forall|p: RwLockProcessPtr| #![trigger table_view(u2, p)] table_view(u2, p) == table_view(u, p)
    &&& forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] table_maps(u2, p) == table_maps(u, p)
}

/// Every cpu inside a syscall that write-holds its own container records an owner in that container (G44, `u_gaps.md`). The
/// container lock step records the owner and only a step that releases the container clears it; the world frames keep
/// lock modes but not owners, so the world assumes this of every state its steps reach rather than proving it.
pub open spec fn held_own_containers_owned(u: KernelU) -> bool {
    forall|x: CpuId| #![trigger u.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && !cpu_outside(u, x)
        && u.ctn_mp.dom().contains(u.cpu_arr[x as int].owning_ctn)
        && u.ctn_mp[u.cpu_arr[x as int].owning_ctn].lock_state == (LockStateU::WriteLocked { writer: x })
        ==> u.ctn_mp[u.cpu_arr[x as int].owning_ctn].write_owner is Some
}

/// `d` write-holds its cpu and its container and nothing of its running thread, which records no progress: where a step
/// that releases the held cpu and container starts (`held_label_step_implies_thread_idle`).
pub open spec fn held_idle(u: KernelU, d: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, d) && u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d })
    &&& u.ctn_mp.dom().contains(u.cpu_arr[d as int].owning_ctn)
    &&& u.ctn_mp[u.cpu_arr[d as int].owning_ctn].lock_state == (LockStateU::WriteLocked { writer: d })
    &&& thread_idle(u, d)
}

/// The frame of a one-step syscall of `d`, or of the step that closes a call after its container lock step: every other
/// cpu and every pagetable are kept and `d` is outside every syscall after; `d` is outside before and every lock is kept,
/// or `d` holds its cpu and its container and nothing else before and every lock is kept but those two, which it releases.
pub open spec fn single_step_frame(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& others_kept(u, u2, d)
    &&& cpu_outside(u2, d)
    &&& cpu_outside(u, d) && object_locks_same(u, u2) || held_idle(u, d) && object_locks_same(cpu_and_container_unlocked(u, d), u2)
    &&& tables_kept(u, u2)
    &&& !table_op(u, d) && !table_op(u2, d)
}

/// The frame of an environment event of the cpu `d` of a running victim, which its killer write-holds: every other cpu, every
/// lock, and every pagetable are kept, and `d` keeps its lock, mark, thread, and process and stays a held victim cpu.
pub open spec fn victim_env_frame(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    &&& others_kept(u, u2, d)
    &&& cpu_held_victim(u, d) && cpu_held_victim(u2, d)
    &&& u2.cpu_arr[d as int].lock_state == u.cpu_arr[d as int].lock_state && u2.cpu_arr[d as int].being_killed == u.cpu_arr[d as int].being_killed
    &&& u2.cpu_arr[d as int].current_thrd == u.cpu_arr[d as int].current_thrd && u2.cpu_arr[d as int].current_prc == u.cpu_arr[d as int].current_prc
    &&& object_locks_same(u, u2)
    &&& tables_kept(u, u2)
    &&& !table_op(u, d) && !table_op(u2, d)
}

/// After the step `d` is outside, or runs inside its kernel step, or kept the mode it had inside.
pub open spec fn op_in_step_kept(u: KernelU, u2: KernelU, d: CpuId) -> bool {
    !cpu_outside(u2, d) ==> u2.cpu_arr[d as int].op is InStep || (!cpu_outside(u, d) && u2.cpu_arr[d as int].op == u.cpu_arr[d as int].op)
}

/// A one-step frame gives up no foreign hold: the only lock it may change is `d`'s own container's.
pub proof fn single_step_frame_implies_foreign_holds_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires single_step_frame(u, u2, d),
    ensures foreign_holds_kept(u, u2, d),
{
    if !cpu_outside(u, d) {
        let m = cpu_and_container_unlocked(u, d);
        let own = u.cpu_arr[d as int].owning_ctn;
        assert forall|ctn: RwLockContainerPtr| #![trigger u2.ctn_mp[ctn]] u.ctn_mp.dom().contains(ctn) && u.ctn_mp[ctn].lock_state is WriteLocked
            && u.ctn_mp[ctn].lock_state->WriteLocked_writer != d implies u2.ctn_mp[ctn].lock_state == u.ctn_mp[ctn].lock_state by {
            assert(m.ctn_mp.dom().contains(ctn) && ctn != own && m.ctn_mp[ctn] == u.ctn_mp[ctn]);
        };
        assert forall|ctn: RwLockContainerPtr| #![trigger u2.ctn_mp[ctn]] u.ctn_mp.dom().contains(ctn) && u.ctn_mp[ctn].cpu_set_lock is WriteLocked
            && u.ctn_mp[ctn].cpu_set_lock->WriteLocked_writer != d implies u2.ctn_mp[ctn].cpu_set_lock == u.ctn_mp[ctn].cpu_set_lock by {
            assert(m.ctn_mp.dom().contains(ctn) && m.ctn_mp[ctn].cpu_set_lock == u.ctn_mp[ctn].cpu_set_lock);
        };
    }
}

/// A step that changes no lock gives up no foreign hold.
pub proof fn object_locks_same_implies_foreign_holds_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires object_locks_same(u, u2),
    ensures foreign_holds_kept(u, u2, d),
{}

/// A step of `d` that keeps every other cpu, the threads and child containers they name, every lock read of the pagetables,
/// and every mapping, while `d` holds no table before and after and keeps whether and where it reclaims a table, keeps
/// pagetable lock consistency and VA progress.
pub proof fn tables_kept_implies_table_invariants_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        new_container_locks_held(u),
        pagetable_locks_consistent(u), table_ops_vas(u), new_process_locks_held(u), others_kept(u, u2, d), kill_frame(u, u2, d) || kill_d_frame(u, u2, d),
        tables_kept(u, u2), !table_op(u, d), !table_op(u2, d), !table_sharer(u, d), !table_sharer(u2, d),
        table_killer(u2, d) == table_killer(u, d), table_killer(u, d) ==> table_killer_proc(u2, d) == table_killer_proc(u, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2),
{
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    table_views_same_implies_locks_consistent_kept(u, u2, d);
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_vas(u2, c) by {
        assert(cpu_kept(u, u2, c) && other_cpu_unchanged(u, u2, c));
        assert(table_op(u, c));
        assert(table_op_vas(u, c));
        assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c)));
    };
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_vas(u2, c) by {
        assert(cpu_kept(u, u2, c) && other_cpu_unchanged(u, u2, c));
        assert(table_sharer(u, c) && sharer_vas(u, c));
        assert(table_maps(u2, table_proc(u, c)) == table_maps(u, table_proc(u, c)));
        if sharer_child(u, c) is Some {
            let ch = sharer_child(u, c)->Some_0;
            assert(table_maps(u2, ch) == table_maps(u, ch));
        }
    };
}

/// A set of addresses that holds `x` has a least member: descend through smaller members, which cannot go on forever.
pub proof fn vaddr_set_member_implies_least_member_exists(s: Set<VAddr>, x: VAddr)
    requires s.contains(x),
    ensures exists|y: VAddr| s.contains(y) && forall|z: VAddr| #[trigger] s.contains(z) ==> y <= z,
    decreases x,
{
    if exists|z: VAddr| s.contains(z) && z < x {
        let z = choose|z: VAddr| s.contains(z) && z < x;
        vaddr_set_member_implies_least_member_exists(s, z);
    } else {
        assert(forall|z: VAddr| #[trigger] s.contains(z) ==> x <= z);
    }
}
} // verus!
