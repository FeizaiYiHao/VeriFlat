use vstd::prelude::*;
use crate::*;

verus! {
/// The cpu runs a process of its existing, live container, neither the cpu nor the container is locked, and the cpu does not
/// write-hold the thread it runs: the call may write-lock the container for the process's depth.
#[verifier::opaque]
pub open spec fn container_lock_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is Unlocked
    &&& cpu.state is Running
    &&& !cpu.being_killed
    &&& cpu.current_prc is Some
    &&& old_u.prc_mp.dom().contains(cpu.current_prc->Some_0)
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& container.lock_state is Unlocked
    &&& !container.being_killed
    &&& cpu_thread_not_held(old_u, cpu_id)
}

/// Locking write-locks the cpu, which enters its kernel step, and its container with the running process's depth as the
/// container's write owner, and changes nothing else.
#[verifier::opaque]
pub open spec fn container_lock_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    new_u == (KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
        ctn_mp: old_u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
            lock_state: LockStateU::WriteLocked { writer: cpu_id }, write_owner: Some(LockOwnerId::Some(old_u.prc_mp.spec_index(cpu.current_prc->Some_0).depth)),
            ..old_u.ctn_mp.spec_index(cpu.owning_ctn)
        }),
        ..old_u
    })
}

/// The cpu and its container are write-locked by the cpu, the container with the depth of the process the cpu runs as its
/// write owner: the state a call is in between its container lock step and its next step.
pub open spec fn cpu_and_container_held(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_arr.spec_index(cpu_id as int);
    let container = u.ctn_mp.spec_index(cpu.owning_ctn);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& u.cpu_arr.len() == NUM_CPUS
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& cpu.current_prc is Some
    &&& u.prc_mp.dom().contains(cpu.current_prc->Some_0)
    &&& u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& container.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& container.write_owner == Some(LockOwnerId::Some(u.prc_mp.spec_index(cpu.current_prc->Some_0).depth))
}

/// `u` with the write locks of the cpu and of its container released and the cpu back from its kernel step.
pub open spec fn cpu_and_container_unlocked(u: KernelU, cpu_id: CpuId) -> KernelU {
    let cpu = u.cpu_arr.spec_index(cpu_id as int);
    KernelU {
        cpu_arr: u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        ctn_mp: u.ctn_mp.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..u.ctn_mp.spec_index(cpu.owning_ctn) }),
        ..u
    }
}

/// The thread cpu `cpu_id` runs, if any, is not write-locked by the cpu: the cpu is not inside a call that has write-locked its
/// running thread, as kill_container, new_container, new_endpoint, and thread_exit do from their enter step to their last one.
pub open spec fn cpu_thread_not_held(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_arr.spec_index(cpu_id as int);
    cpu.current_thrd is Some && u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
        ==> u.thrd_mp.spec_index(cpu.current_thrd->Some_0).lock_state != (LockStateU::WriteLocked { writer: cpu_id })
}

/// Releasing runs while the cpu and its container are write-locked by the cpu, the container under a recorded owner, and the
/// thread the cpu runs, if any, is not write-locked by the cpu; the cpu may have gone Idle (the exit of a container's root
/// process).
#[verifier::opaque]
pub open spec fn container_release_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = old_u.cpu_arr.spec_index(cpu_id as int);
    let container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& old_u.cpu_arr.len() == NUM_CPUS
    &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& container.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& container.write_owner is Some
    &&& cpu_thread_not_held(old_u, cpu_id)
}

/// Releasing unlocks the cpu and its container, returns the cpu from its kernel step, and changes nothing else, when the
/// call's later checks reject it.
#[verifier::opaque]
pub open spec fn container_release_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool { new_u == cpu_and_container_unlocked(old_u, cpu_id) }

/// The state from which the second section of a call that write-locks its container in its first step starts: the old
/// state of the call's second recorded step, or `pre` when the call recorded fewer than two steps.
pub open spec fn second_section_state(trace: Seq<KernelStep>, pre: KernelU) -> KernelU {
    if trace.len() > 1 { trace.spec_index(1).old_u } else { pre }
}
} // verus!
