use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_process::syscall_kill_process_spec::{
    kill_killer, kill_process_target, kill_process_stage, kill_process_target_empty, kill_process_middle_step, kill_process_table_phase_step, kill_process_retire_step,
    kill_process_make_dangling_step, kill_process_mark_thread_step, kill_process_dangling_caller_woken_step_pre, kill_process_dangling_caller_woken_step,
    kill_process_dangling_caller_freed_step_pre, kill_process_dangling_caller_freed_step,
};

verus! {
/// The result of `syscall_kill_container`, in the implementation's check order: from the state at entry `pre`, a killed
/// container and a container write-held by a live owner below the running process's depth; from `mid`, the state the
/// call's second section starts from once its container lock step holds the container, a killed process or thread, a
/// child index past the container's children, and a child container already being killed. A kill otherwise succeeds. A
/// cpu no longer Running or marked by a killer returns CpuIdle first.
pub open spec fn kill_container_syscall_result(pre: KernelU, mid: KernelU, cpu_id: CpuId, child_idx: usize) -> RetValueType {
    let cpu = pre.cpu_arr.spec_index(cpu_id as int);
    let container = pre.ctn_mp.spec_index(cpu.owning_ctn);
    let lock_owner = container.write_owner;
    let held_container = mid.ctn_mp.spec_index(cpu.owning_ctn);
    if !(cpu.state is Running) || cpu.being_killed { RetValueType::CpuIdle }
    else if container.being_killed { RetValueType::ErrorContainerKilled }
    else if lock_owner is Some && lock_owner->Some_0 < LockOwnerId::Some(pre.prc_mp.spec_index(cpu.current_prc->Some_0).depth) { RetValueType::ErrorContainerLockOrderConflict }
    else if mid.prc_mp.spec_index(cpu.current_prc->Some_0).being_killed { RetValueType::ErrorProcessKilled }
    else if mid.thrd_mp.spec_index(cpu.current_thrd->Some_0).being_killed { RetValueType::ErrorThreadKilled }
    else if child_idx >= held_container.children.len() { RetValueType::ErrorInvalidChild }
    else if mid.ctn_mp.spec_index(held_container.children.spec_index(child_idx as int)).being_killed { RetValueType::ErrorContainerKilled }
    else { RetValueType::Success }
}

/// The marked container the container kill works on.
pub open spec fn kill_container_target(u: KernelU, cpu_id: CpuId) -> RwLockContainerPtr { u.thrd_mp.spec_index(kill_killer(u, cpu_id)).syscall_progress->Some_0->KillContainer_ctn_ptr }

/// Where the container kill stands at its target.
pub open spec fn kill_container_stage(u: KernelU, cpu_id: CpuId) -> ContainerKillStage { u.thrd_mp.spec_index(kill_killer(u, cpu_id)).syscall_progress->Some_0->KillContainer_stage }

/// The killer's progress after moving to `ctn_ptr` at `stage`.
pub open spec fn kill_container_progress(ctn_ptr: RwLockContainerPtr, stage: ContainerKillStage) -> Option<SyscallProgress> {
    Some(SyscallProgress::KillContainer { ctn_ptr, stage })
}

/// The killer's thread with its progress replaced by the container kill at `ctn_ptr` in `stage`.
pub open spec fn kill_container_killer_at(u: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, stage: ContainerKillStage) -> ThreadU {
    ThreadU { syscall_progress: kill_container_progress(ctn_ptr, stage), ..u.thrd_mp.spec_index(kill_killer(u, cpu_id)) }
}

/// The live cpu runs a live thread of a live process in a live container, the thread has no syscall in progress, and the
/// container's child at `child_idx` is live. The cpu and the container are held by the cpu since the container lock step;
/// the process, the thread, and the child are unlocked.
#[verifier::opaque]
pub open spec fn kill_container_enter_step_pre(old_u: KernelU, cpu_id: CpuId, child_idx: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
    let process = old_u.prc_mp.spec_index(cpu.current_prc->Some_0);
    let child_ctn_ptr = container.children.spec_index(child_idx as int);
    &&& cpu_runs_live_thread_at_entry(old_u, cpu_id)
    &&& cpu_and_container_held(old_u, cpu_id)
    &&& !container.being_killed
    &&& process.lock_state is Unlocked
    &&& !process.being_killed
    &&& old_u.thrd_mp.spec_index(cpu.current_thrd->Some_0).lock_state is Unlocked
    &&& child_idx < container.children.len()
    &&& old_u.ctn_mp.dom().contains(child_ctn_ptr)
    &&& !old_u.ctn_mp.spec_index(child_ctn_ptr).being_killed
    &&& old_u.ctn_mp.spec_index(child_ctn_ptr).lock_state is Unlocked
}

/// Entering write-locks the process and the thread, marks the child container at `child_idx` for the kill and write-locks
/// it, and records that the kill walks the child.
#[verifier::opaque]
pub open spec fn kill_container_enter_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, child_idx: usize) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let killer_ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    let child_ctn_ptr = old_u.ctn_mp.spec_index(killer_ctn_ptr).children.spec_index(child_idx as int);
    new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(child_ctn_ptr, ContainerU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..old_u.ctn_mp.spec_index(child_ctn_ptr) }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..old_u.prc_mp.spec_index(prc_ptr) }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: kill_container_progress(child_ctn_ptr, ContainerKillStage::Walk), ..old_u.thrd_mp.spec_index(thrd_ptr)
        }),
        ..old_u
    })
}

/// Every container kill step after entering runs while the killer holds its cpu, its cpu's container, its process,
/// and itself, records a container kill, and holds the marked target container of the kill, which lies below its cpu's
/// container.
#[verifier::opaque]
pub open spec fn kill_container_middle_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let killer_thread = old_u.thrd_mp.spec_index(kill_killer(old_u, cpu_id));
    let target_container = old_u.ctn_mp.spec_index(kill_container_target(old_u, cpu_id));
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& old_u.ctn_mp.spec_index(cpu.owning_ctn).lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.prc_mp.dom().contains(cpu.current_prc->Some_0)
    &&& old_u.prc_mp.spec_index(cpu.current_prc->Some_0).lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.thrd_mp.dom().contains(kill_killer(old_u, cpu_id))
    &&& killer_thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& killer_thread.syscall_progress is Some
    &&& killer_thread.syscall_progress->Some_0 is KillContainer
    &&& old_u.ctn_mp.dom().contains(kill_container_target(old_u, cpu_id))
    &&& target_container.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& target_container.being_killed
    &&& target_container.uppertree_seq.contains(cpu.owning_ctn)
}

/// The kill descends from its target into the target's first child container, unlocked and unmarked, which it marks and
/// write-locks.
#[verifier::opaque]
pub open spec fn kill_container_mark_child_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let target_container = old_u.ctn_mp.spec_index(kill_container_target(old_u, cpu_id));
    let child_ctn_ptr = target_container.children.spec_index(0);
    let child_container = old_u.ctn_mp.spec_index(child_ctn_ptr);
    &&& kill_container_stage(old_u, cpu_id) is Walk
    &&& 0 < target_container.children.len()
    &&& old_u.ctn_mp.dom().contains(child_ctn_ptr)
    &&& child_container.lock_state is Unlocked
    &&& !child_container.being_killed
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(child_ctn_ptr, ContainerU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..child_container }),
        thrd_mp: old_u.thrd_mp.insert(kill_killer(old_u, cpu_id), kill_container_killer_at(old_u, cpu_id, child_ctn_ptr, ContainerKillStage::Walk)),
        ..old_u
    })
}

/// The target without child containers but with processes marks and write-locks its unlocked and unmarked root process,
/// and the kill walks that process.
#[verifier::opaque]
pub open spec fn kill_container_mark_root_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = kill_container_target(old_u, cpu_id);
    let target_container = old_u.ctn_mp.spec_index(ctn_ptr);
    let root_prc_ptr = target_container.root_prc;
    let root_process = old_u.prc_mp.spec_index(root_prc_ptr);
    &&& kill_container_stage(old_u, cpu_id) is Walk
    &&& target_container.children.len() == 0
    &&& !target_container.owned_prcs.is_empty()
    &&& old_u.prc_mp.dom().contains(root_prc_ptr)
    &&& root_process.lock_state is Unlocked
    &&& !root_process.being_killed
    &&& new_u == (KernelU {
        prc_mp: old_u.prc_mp.insert(root_prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..root_process }),
        thrd_mp: old_u.thrd_mp.insert(kill_killer(old_u, cpu_id),
            kill_container_killer_at(old_u, cpu_id, ctn_ptr, ContainerKillStage::Process { prc_ptr: root_prc_ptr, stage: KillStage::Walk })),
        ..old_u
    })
}

/// Retiring the target's empty zombie root process removes it from the process map and from the target's processes,
/// clears the target's zombie flag, raises the target's 4K quota by an amount left open, and the kill walks the target
/// again.
#[verifier::opaque]
pub open spec fn kill_container_retire_root_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = kill_container_target(old_u, cpu_id);
    let target_container = old_u.ctn_mp.spec_index(ctn_ptr);
    let root_prc_ptr = kill_process_target(old_u, cpu_id);
    let root_process = old_u.prc_mp.spec_index(root_prc_ptr);
    let quota_4k = new_u.ctn_mp.spec_index(ctn_ptr).quota_4k;
    &&& kill_container_stage(old_u, cpu_id) is Process
    &&& kill_process_stage(old_u, cpu_id) is Retire
    &&& old_u.prc_mp.dom().contains(root_prc_ptr)
    &&& kill_process_target_empty(old_u, cpu_id)
    &&& root_process.zombie
    &&& root_process.parent is None
    &&& root_process.owning_ctn == ctn_ptr
    &&& target_container.quota_4k < quota_4k
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { zombie: false, owned_prcs: target_container.owned_prcs.remove(root_prc_ptr), quota_4k, ..target_container }),
        prc_mp: old_u.prc_mp.remove(root_prc_ptr),
        thrd_mp: old_u.thrd_mp.insert(kill_killer(old_u, cpu_id), kill_container_killer_at(old_u, cpu_id, ctn_ptr, ContainerKillStage::Walk)),
        ..old_u
    })
}

/// The target without child containers and processes marks and write-locks its unlocked cpu set and moves on to its
/// cpus.
#[verifier::opaque]
pub open spec fn kill_container_mark_cpu_set_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = kill_container_target(old_u, cpu_id);
    let target_container = old_u.ctn_mp.spec_index(ctn_ptr);
    &&& kill_container_stage(old_u, cpu_id) is Walk
    &&& target_container.children.len() == 0
    &&& target_container.owned_prcs.is_empty()
    &&& target_container.cpu_set_lock is Unlocked
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id }, cpu_set_killed: true, ..target_container }),
        thrd_mp: old_u.thrd_mp.insert(kill_killer(old_u, cpu_id), kill_container_killer_at(old_u, cpu_id, ctn_ptr, ContainerKillStage::Cpus)),
        ..old_u
    })
}

/// While the killer write-holds the target's cpu set, the lowest-numbered cpu the target still owns, an unlocked Idle or Off
/// cpu, moves, in the same state, to the killer's container, and the target drops its offline request for that cpu.
#[verifier::opaque]
pub open spec fn kill_container_move_cpu_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = kill_container_target(old_u, cpu_id);
    let target_container = old_u.ctn_mp.spec_index(ctn_ptr);
    let killer_ctn_ptr = old_u.cpu_arr.spec_index(cpu_id as int).owning_ctn;
    let moved = Set::range(0usize, NUM_CPUS).filter(|moved_cpu_id: CpuId| old_u.cpu_arr.spec_index(moved_cpu_id as int) != new_u.cpu_arr.spec_index(moved_cpu_id as int));
    &&& kill_container_stage(old_u, cpu_id) is Cpus
    &&& target_container.cpu_set_lock == (LockStateU::WriteLocked { writer: cpu_id })
    &&& new_u.cpu_arr.len() == old_u.cpu_arr.len()
    &&& moved.len() == 1
    &&& forall|moved_cpu_id: CpuId| #![trigger moved.contains(moved_cpu_id)] moved.contains(moved_cpu_id) ==> {
        let cpu = old_u.cpu_arr.spec_index(moved_cpu_id as int);
        &&& cpu.owning_ctn == ctn_ptr
        &&& forall|other_cpu_id: int| #![trigger old_u.cpu_arr.spec_index(other_cpu_id)] 0 <= other_cpu_id < moved_cpu_id ==> old_u.cpu_arr.spec_index(other_cpu_id).owning_ctn != ctn_ptr
        &&& cpu.state is Idle || cpu.state is Off
        &&& cpu.lock_state is Unlocked
        &&& new_u.cpu_arr.spec_index(moved_cpu_id as int) == (CpuU { owning_ctn: killer_ctn_ptr, ..cpu })
    }
    &&& new_u == (KernelU {
        cpu_arr: new_u.cpu_arr,
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU {
            cpu_offline_requests: Seq::new(NUM_CPUS as nat, |i: int| target_container.cpu_offline_requests.spec_index(i) && !moved.contains(i as CpuId)), ..target_container
        }),
        ..old_u
    })
}

/// The target owning no cpu, whose cpu set the killer write-holds, moves on to its free pages.
#[verifier::opaque]
pub open spec fn kill_container_start_pages_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = kill_container_target(old_u, cpu_id);
    &&& kill_container_stage(old_u, cpu_id) is Cpus
    &&& old_u.ctn_mp.spec_index(ctn_ptr).cpu_set_lock == (LockStateU::WriteLocked { writer: cpu_id })
    &&& forall|i: int| #![trigger old_u.cpu_arr.spec_index(i)] 0 <= i < NUM_CPUS ==> old_u.cpu_arr.spec_index(i).owning_ctn != ctn_ptr
    &&& new_u == (KernelU { thrd_mp: old_u.thrd_mp.insert(kill_killer(old_u, cpu_id), kill_container_killer_at(old_u, cpu_id, ctn_ptr, ContainerKillStage::Pages)), ..old_u })
}

/// One free page of `size` moves from the target to the killer's container: the target's owned pages lose the 4K pages
/// it spans and the killer's container gains them, and one page of `size` of quota moves with it. The moved set is the
/// 4K pages of one aligned 2M or 1G page; the step only counts them, and their alignment lives in the K state. Sizes move
/// in order 4K, 2M, 1G: a 2M page moves only once the target has no 4K quota left, a 1G page once it has no 4K or 2M quota.
#[verifier::opaque]
pub open spec fn kill_container_move_page_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, size: PageSize) -> bool {
    let ctn_ptr = kill_container_target(old_u, cpu_id);
    let target_container = old_u.ctn_mp.spec_index(ctn_ptr);
    let killer_ctn_ptr = old_u.cpu_arr.spec_index(cpu_id as int).owning_ctn;
    let killer_container = old_u.ctn_mp.spec_index(killer_ctn_ptr);
    let kept = new_u.ctn_mp.spec_index(ctn_ptr).owned_pgs;
    let moved = target_container.owned_pgs.difference(kept);
    &&& kill_container_stage(old_u, cpu_id) is Pages
    &&& killer_ctn_ptr != ctn_ptr
    &&& kept.subset_of(target_container.owned_pgs)
    &&& moved.len() == match size { PageSize::SZ4k => 1nat, PageSize::SZ2m => 512nat, PageSize::SZ1g => 512 * 512nat }
    &&& 0 < match size { PageSize::SZ4k => target_container.quota_4k, PageSize::SZ2m => target_container.quota_2m, PageSize::SZ1g => target_container.quota_1g }
    &&& size is SZ2m ==> target_container.quota_4k == 0
    &&& size is SZ1g ==> target_container.quota_4k == 0 && target_container.quota_2m == 0
    &&& new_u == (KernelU {
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, match size {
            PageSize::SZ4k => ContainerU { owned_pgs: kept, quota_4k: (target_container.quota_4k - 1) as usize, ..target_container },
            PageSize::SZ2m => ContainerU { owned_pgs: kept, quota_2m: (target_container.quota_2m - 1) as usize, ..target_container },
            PageSize::SZ1g => ContainerU { owned_pgs: kept, quota_1g: (target_container.quota_1g - 1) as usize, ..target_container },
        }).insert(killer_ctn_ptr, match size {
            PageSize::SZ4k => ContainerU { owned_pgs: killer_container.owned_pgs.union(moved), quota_4k: (killer_container.quota_4k + 1) as usize, ..killer_container },
            PageSize::SZ2m => ContainerU { owned_pgs: killer_container.owned_pgs.union(moved), quota_2m: (killer_container.quota_2m + 1) as usize, ..killer_container },
            PageSize::SZ1g => ContainerU { owned_pgs: killer_container.owned_pgs.union(moved), quota_1g: (killer_container.quota_1g + 1) as usize, ..killer_container },
        }),
        ..old_u
    })
}

/// The target without free pages left starts retiring.
#[verifier::opaque]
pub open spec fn kill_container_start_retire_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = kill_container_target(old_u, cpu_id);
    let target_container = old_u.ctn_mp.spec_index(ctn_ptr);
    &&& kill_container_stage(old_u, cpu_id) is Pages
    &&& target_container.quota_4k == 0
    &&& target_container.quota_2m == 0
    &&& target_container.quota_1g == 0
    &&& new_u == (KernelU { thrd_mp: old_u.thrd_mp.insert(kill_killer(old_u, cpu_id), kill_container_killer_at(old_u, cpu_id, ctn_ptr, ContainerKillStage::Retire)), ..old_u })
}

/// Retiring the empty target removes it from the container map, from its parent's
/// children, and from every ancestor's subtree; the killer's container takes over every page the target owns, its 4K
/// quota rises by the five 4K object pages and its 2M quota by the two 2M object pages, and the kill walks the parent again.
#[verifier::opaque]
pub open spec fn kill_container_retire_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let ctn_ptr = kill_container_target(old_u, cpu_id);
    let target_container = old_u.ctn_mp.spec_index(ctn_ptr);
    let parent_ctn_ptr = target_container.parent->Some_0;
    let killer_ctn_ptr = old_u.cpu_arr.spec_index(cpu_id as int).owning_ctn;
    let killer_container = old_u.ctn_mp.spec_index(killer_ctn_ptr);
    let quota_4k = new_u.ctn_mp.spec_index(killer_ctn_ptr).quota_4k;
    let quota_2m = new_u.ctn_mp.spec_index(killer_ctn_ptr).quota_2m;
    &&& kill_container_stage(old_u, cpu_id) is Retire
    &&& target_container.children.len() == 0
    &&& target_container.owned_prcs.is_empty()
    &&& target_container.parent is Some
    &&& old_u.ctn_mp.dom().contains(parent_ctn_ptr)
    &&& killer_ctn_ptr != ctn_ptr
    &&& killer_container.quota_4k + 5 == quota_4k
    &&& killer_container.quota_2m + 2 == quota_2m
    &&& new_u == (KernelU {
        ctn_mp: Map::new(old_u.ctn_mp.dom().remove(ctn_ptr), |c: RwLockContainerPtr| {
            let container = old_u.ctn_mp.spec_index(c);
            ContainerU {
                children: if c == parent_ctn_ptr { container.children.remove_value(ctn_ptr) } else { container.children },
                subtree_set: if target_container.uppertree_seq.contains(c) { container.subtree_set.remove(ctn_ptr) } else { container.subtree_set },
                owned_pgs: if c == killer_ctn_ptr { container.owned_pgs.union(target_container.owned_pgs) } else { container.owned_pgs },
                quota_4k: if c == killer_ctn_ptr { quota_4k } else { container.quota_4k },
                quota_2m: if c == killer_ctn_ptr { quota_2m } else { container.quota_2m },
                ..container
            }
        }),
        thrd_mp: old_u.thrd_mp.insert(kill_killer(old_u, cpu_id), kill_container_killer_at(old_u, cpu_id, parent_ctn_ptr, ContainerKillStage::Walk)),
        ..old_u
    })
}

/// A step between entering and finishing: a step of a process kill inside a marked container, or, for the marked
/// target container, descending into a child container, marking its root process, retiring its root process, moving
/// on to its cpus with its cpu set marked, moving one cpu, moving on to its free pages, moving one free page, starting
/// to retire it, or retiring it.
pub open spec fn kill_container_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let old_u = step.old_u;
    let new_u = step.new_u;
    ||| kill_process_middle_step(step, cpu_id)
    ||| {
        &&& kill_container_middle_step_pre(old_u, cpu_id)
        &&& {
            ||| kill_container_mark_child_step(old_u, new_u, cpu_id)
            ||| kill_container_mark_root_step(old_u, new_u, cpu_id)
            ||| kill_container_retire_root_step(old_u, new_u, cpu_id)
            ||| kill_container_mark_cpu_set_step(old_u, new_u, cpu_id)
            ||| kill_container_move_cpu_step(old_u, new_u, cpu_id)
            ||| kill_container_start_pages_step(old_u, new_u, cpu_id)
            ||| kill_container_move_page_step(old_u, new_u, cpu_id, PageSize::SZ4k)
            ||| kill_container_move_page_step(old_u, new_u, cpu_id, PageSize::SZ2m)
            ||| kill_container_move_page_step(old_u, new_u, cpu_id, PageSize::SZ1g)
            ||| kill_container_start_retire_step(old_u, new_u, cpu_id)
            ||| kill_container_retire_step(old_u, new_u, cpu_id)
        }
    }
}

/// Finishing runs once the kill walks the killer's own container again: the killer holds its cpu, its cpu's container,
/// its process, and itself.
#[verifier::opaque]
pub open spec fn kill_container_exit_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_prc is Some
    &&& cpu.current_thrd is Some
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& old_u.ctn_mp.spec_index(cpu.owning_ctn).lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.prc_mp.dom().contains(prc_ptr)
    &&& old_u.prc_mp.spec_index(prc_ptr).lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.thrd_mp.dom().contains(thrd_ptr)
    &&& old_u.thrd_mp.spec_index(thrd_ptr).lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.thrd_mp.spec_index(thrd_ptr).syscall_progress == kill_container_progress(cpu.owning_ctn, ContainerKillStage::Walk)
}

/// Finishing clears the kill's progress and unlocks the killer's thread, process, container, and cpu, which leaves its
/// kernel step.
#[verifier::opaque]
pub open spec fn kill_container_exit_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let killer_ctn_ptr = cpu.owning_ctn;
    let prc_ptr = cpu.current_prc->Some_0;
    let thrd_ptr = cpu.current_thrd->Some_0;
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        ctn_mp: old_u.ctn_mp.insert(killer_ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp.spec_index(killer_ctn_ptr) }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..old_u.prc_mp.spec_index(prc_ptr) }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        ..old_u
    })
}

/// The partial trace of a container kill before finishing: one enter step from `pre` followed by middle steps, each a
/// step of a process kill it runs inside a marked container or a step of its own.
#[verifier::opaque]
pub open spec fn kill_container_partial_trace(trace: Seq<KernelStep>, pre: KernelU, cpu_id: CpuId, child_idx: usize) -> bool {
    &&& 1 <= trace.len()
    &&& trace.spec_index(0).old_u == pre
    &&& kill_container_enter_step_pre(pre, cpu_id, child_idx)
    &&& kill_container_enter_step(pre, trace.spec_index(0).new_u, cpu_id, child_idx)
    &&& forall|j: int| #![trigger trace.spec_index(j)] 0 < j < trace.len() ==> kill_container_middle_step(trace.spec_index(j), cpu_id)
}

/// The trace of a container kill from its enter step on: the partial trace from `pre`, the state the call's second section
/// starts from, followed by the exit step. Each retired process accounts for at most `3 * process_tables_step_bound()` steps that
/// work on tables. The factor is 3 because the
/// container scope records one credit step per page-table leaf, one hide step and at most one credit step per IOMMU leaf,
/// and one step per table page, where a process kill records one step per IOMMU leaf alone. The steps at the container's
/// own stages (walking containers, moving cpus and free pages, retiring containers) stay outside this bound. Those own-stage
/// steps, free page moves aside, number at most `NUM_CPUS + 6` per retired container: one step descends into it, at most one
/// marks its root process, one marks its cpu set, one moves each of the at most `NUM_CPUS` cpus it owns once its cpu set is
/// marked (no cpu joins it then), one moves to its free pages, one starts and one ends its retirement. The other steps at
/// its processes number at most 2 per retired process (descending into it, and locking its table or retiring it as a
/// zombie), 35 (`MAX_NUM_ENDPOINT_DESCRIPTORS + 3`) per thread taken from a process (a marked thread: taking it, marking the cpu it runs on, killing it, unlinking it;
/// a thread waiting for a reply: one step per descriptor it holds, at most one step locking its dead caller, and the cut), and one
/// per killed-thread reclaim step. The bounds are per retired or taken object rather than fixed at entry because a
/// descendant not yet marked can still create containers, processes and threads, and receive cpus, until the kill reaches
/// it. Free page moves number at most `3 * NUM_PAGES` per retired container: one move per page in each of its 4K, 2M and
/// 1G allocators' global pools, which hold at most `NUM_PAGES` pages each and which the kill write-holds, with the
/// container's processes retired and its cpus gone, from the length it reads to the last move. Killed-thread reclaim steps
/// stay a count.
#[verifier::opaque]
pub open spec fn kill_container_entered_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize) -> bool {
    let last = trace.last();
    &&& 2 <= trace.len()
    &&& kill_container_partial_trace(trace.drop_last(), pre, cpu_id, child_idx)
    &&& last.new_u == post
    &&& kill_container_exit_step_pre(last.old_u, cpu_id)
    &&& kill_container_exit_step(last.old_u, post, cpu_id)
    &&& kill_container_table_count(trace.drop_last(), cpu_id) <= 3 * process_tables_step_bound() * kill_container_retire_count(trace.drop_last(), cpu_id)
    &&& kill_container_own_count(trace.drop_last(), cpu_id) <= (NUM_CPUS + 6) * kill_container_ctn_retire_count(trace.drop_last(), cpu_id)
    &&& kill_container_page_move_count(trace.drop_last(), cpu_id) <= 3 * NUM_PAGES * kill_container_ctn_retire_count(trace.drop_last(), cpu_id)
    &&& kill_container_other_count(trace.drop_last(), cpu_id)
        <= 2 * kill_container_retire_count(trace.drop_last(), cpu_id) + 35 * kill_container_thread_count(trace.drop_last(), cpu_id) + kill_container_reclaim_count(trace.drop_last(), cpu_id)
}

/// The number of steps after the first in `trace` that start while the container kill works on the tables of the process
/// it kills: at a process of its target, with that process kill reclaiming, returning quota, making a zombie, or retiring.
#[verifier::opaque]
pub open spec fn kill_container_table_count(trace: Seq<KernelStep>, cpu_id: CpuId) -> nat
    decreases trace.len(),
{
    if trace.len() <= 1 { 0 }
    else {
        kill_container_table_count(trace.drop_last(), cpu_id)
            + if kill_container_stage(trace.last().old_u, cpu_id) is Process && kill_process_table_phase_step(trace.last(), cpu_id) { 1nat } else { 0nat }
    }
}

/// The number of steps after the first in `trace` that retire a process of the target: a process with a parent, or the
/// target's root process.
#[verifier::opaque]
pub open spec fn kill_container_retire_count(trace: Seq<KernelStep>, cpu_id: CpuId) -> nat
    decreases trace.len(),
{
    if trace.len() <= 1 { 0 }
    else {
        let step = trace.last();
        kill_container_retire_count(trace.drop_last(), cpu_id)
            + if (kill_container_stage(step.old_u, cpu_id) is Process && kill_process_retire_step(step.old_u, step.new_u, cpu_id))
                || kill_container_retire_root_step(step.old_u, step.new_u, cpu_id) { 1nat } else { 0nat }
    }
}

/// A step that starts while the container kill stands at one of its own stages: walking containers, moving cpus or free
/// pages, or retiring its target, not at a process of the target.
pub open spec fn kill_container_own_stage_step(step: KernelStep, cpu_id: CpuId) -> bool {
    let progress = step.old_u.thrd_mp.spec_index(kill_killer(step.old_u, cpu_id)).syscall_progress;
    progress is Some && progress->Some_0 is KillContainer && !(progress->Some_0->KillContainer_stage is Process)
}

/// A step that moves one free page of the target to the killer's container.
pub open spec fn kill_container_page_move_step(step: KernelStep, cpu_id: CpuId) -> bool {
    ||| kill_container_move_page_step(step.old_u, step.new_u, cpu_id, PageSize::SZ4k)
    ||| kill_container_move_page_step(step.old_u, step.new_u, cpu_id, PageSize::SZ2m)
    ||| kill_container_move_page_step(step.old_u, step.new_u, cpu_id, PageSize::SZ1g)
}

/// The number of steps after the first in `trace` at the container kill's own stages, free page moves left out:
/// descending into a child container, marking a root process, moving to cpus, moving one cpu, moving to free pages,
/// starting to retire, and retiring.
#[verifier::opaque]
pub open spec fn kill_container_own_count(trace: Seq<KernelStep>, cpu_id: CpuId) -> nat
    decreases trace.len(),
{
    if trace.len() <= 1 { 0 }
    else {
        kill_container_own_count(trace.drop_last(), cpu_id)
            + if kill_container_own_stage_step(trace.last(), cpu_id) && !kill_container_page_move_step(trace.last(), cpu_id) { 1nat } else { 0nat }
    }
}

/// The number of steps after the first in `trace` that move one free page of the target to the killer's container.
#[verifier::opaque]
pub open spec fn kill_container_page_move_count(trace: Seq<KernelStep>, cpu_id: CpuId) -> nat
    decreases trace.len(),
{
    if trace.len() <= 1 { 0 }
    else {
        kill_container_page_move_count(trace.drop_last(), cpu_id)
            + if kill_container_own_stage_step(trace.last(), cpu_id) && kill_container_page_move_step(trace.last(), cpu_id) { 1nat } else { 0nat }
    }
}

/// The number of steps after the first in `trace` that retire a target container.
#[verifier::opaque]
pub open spec fn kill_container_ctn_retire_count(trace: Seq<KernelStep>, cpu_id: CpuId) -> nat
    decreases trace.len(),
{
    if trace.len() <= 1 { 0 }
    else { kill_container_ctn_retire_count(trace.drop_last(), cpu_id) + if kill_container_retire_step(trace.last().old_u, trace.last().new_u, cpu_id) { 1nat } else { 0nat } }
}

/// The number of steps after the first in `trace` at a process of the target outside its table phase: walking, marking,
/// locking a table or retiring a zombie straight away, and the thread stage.
#[verifier::opaque]
pub open spec fn kill_container_other_count(trace: Seq<KernelStep>, cpu_id: CpuId) -> nat
    decreases trace.len(),
{
    if trace.len() <= 1 { 0 }
    else {
        kill_container_other_count(trace.drop_last(), cpu_id)
            + if !kill_container_own_stage_step(trace.last(), cpu_id)
                && !(kill_container_stage(trace.last().old_u, cpu_id) is Process && kill_process_table_phase_step(trace.last(), cpu_id)) { 1nat } else { 0nat }
    }
}

/// A step that cuts the target's first thread, waiting for a reply, from its caller: it has none, its live caller is woken, or its dead
/// caller is freed.
pub open spec fn kill_process_cut_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let prc_ptr = kill_process_target(old_u, cpu_id);
    let victim_thrd_ptr = old_u.prc_mp.spec_index(prc_ptr).owned_thrds.spec_index(0);
    let caller_ptr = old_u.thrd_mp.spec_index(victim_thrd_ptr).caller->Some_0;
    ||| kill_process_make_dangling_step(old_u, new_u, cpu_id)
    ||| kill_process_dangling_caller_woken_step_pre(old_u, cpu_id, prc_ptr, victim_thrd_ptr, caller_ptr)
        && kill_process_dangling_caller_woken_step(old_u, new_u, cpu_id, prc_ptr, victim_thrd_ptr, caller_ptr)
    ||| kill_process_dangling_caller_freed_step_pre(old_u, cpu_id, prc_ptr, victim_thrd_ptr, caller_ptr)
        && kill_process_dangling_caller_freed_step(old_u, new_u, cpu_id, prc_ptr, victim_thrd_ptr, caller_ptr)
}

/// A step that takes a thread from a process of the target: cutting a waiting thread from its caller, or marking a thread at a process
/// stage.
pub open spec fn kill_container_thread_taken_step(step: KernelStep, cpu_id: CpuId) -> bool {
    ||| kill_process_cut_step(step.old_u, step.new_u, cpu_id)
    ||| kill_container_stage(step.old_u, cpu_id) is Process && kill_process_mark_thread_step(step.old_u, step.new_u, cpu_id)
}

/// The number of steps after the first in `trace` that take a thread from a process of the target (`kill_container_thread_taken_step`).
#[verifier::opaque]
pub open spec fn kill_container_thread_count(trace: Seq<KernelStep>, cpu_id: CpuId) -> nat
    decreases trace.len(),
{
    if trace.len() <= 1 { 0 }
    else {
        let step = trace.last();
        kill_container_thread_count(trace.drop_last(), cpu_id)
            + if kill_container_thread_taken_step(step, cpu_id) { 1nat } else { 0nat }
    }
}

/// The number of steps after the first in `trace` that reclaim a killed thread.
#[verifier::opaque]
pub open spec fn kill_container_reclaim_count(trace: Seq<KernelStep>, cpu_id: CpuId) -> nat
    decreases trace.len(),
{
    if trace.len() <= 1 { 0 }
    else { kill_container_reclaim_count(trace.drop_last(), cpu_id) + if kernel_u_killed_thread_reclaim_step(trace.last().old_u, trace.last().new_u, cpu_id) { 1nat } else { 0nat } }
}

/// Complete trace of the call: a rejection at the cpu or the container lock records no step and leaves the state
/// unchanged; a kill is the container lock step followed by the trace from entering; a later rejection is the container lock
/// step followed by the release step.
#[verifier::opaque]
pub open spec fn kill_container_syscall_trace(trace: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, child_idx: usize, ret: RetValueType) -> bool {
    let container = pre.ctn_mp.spec_index(pre.cpu_arr.spec_index(cpu_id as int).owning_ctn);
    if ret is CpuIdle || ret is ErrorContainerLockOrderConflict || (ret is ErrorContainerKilled && container.being_killed) {
        &&& trace.len() == 0
        &&& post == pre
    } else if ret is Success {
        // the container lock step, then enter + middle steps + finish from the state the second section starts from
        &&& 3 <= trace.len()
        &&& trace.spec_index(0).old_u == pre
        &&& container_lock_step_pre(pre, cpu_id)
        &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& kill_container_entered_trace(trace.subrange(1, trace.len() as int), trace.spec_index(1).old_u, post, cpu_id, child_idx)
    } else {
        let last = trace.spec_index(1);
        &&& trace.len() == 2
        &&& trace.spec_index(0).old_u == pre
        &&& container_lock_step_pre(pre, cpu_id)
        &&& container_lock_step(pre, trace.spec_index(0).new_u, cpu_id)
        &&& last.new_u == post
        &&& container_release_step_pre(last.old_u, cpu_id)
        &&& container_release_step(last.old_u, post, cpu_id)
    }
}

/// The result and the complete trace of `syscall_kill_container`.
pub open spec fn kill_container_syscall_spec(pre: KernelU, post: KernelU, trace: Seq<KernelStep>, cpu_id: CpuId, child_idx: usize, ret: RetValueType) -> bool {
    &&& ret == kill_container_syscall_result(pre, second_section_state(trace, pre), cpu_id, child_idx)
    &&& kill_container_syscall_trace(trace, pre, post, cpu_id, child_idx, ret)
}
} // verus!
