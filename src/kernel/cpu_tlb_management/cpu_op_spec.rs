use vstd::prelude::*;
use crate::*;

verus! {
/// Every cpu's running state agrees with its scheduling state, its lock, and where its kernel-call permission sits: a cpu
/// is inside a kernel step exactly when its permission has left the cpu object, and then it write-holds its own lock; a
/// cpu is marked for a kill only while another cpu write-holds it; a cpu that is not Off exists (`cpu_present`).
#[verifier::opaque]
pub open spec fn cpu_op_wf(cpu_op: Seq<CpuOpState>, cpu_arr: CpuLockedArray) -> bool {
    forall|cpu_id: CpuId|
        #![trigger cpu_op.spec_index(cpu_id as int)]
        #![trigger cpu_arr.spec_index(cpu_id).view().view().view()]
        index_valid(NUM_CPUS, cpu_id) ==> {
            let cpu_lock = cpu_arr.spec_index(cpu_id).view();
            let state = cpu_lock.view().view().state;
            let perm = cpu_lock.view().kernel_call_perm();
            let op = cpu_op.spec_index(cpu_id as int);
            &&& op is InStep ==> cpu_lock.wlocked() && cpu_lock.view_ghost() == Some(cpu_id)
            // A kill mark exists only while another cpu write-holds this cpu.
            &&& cpu_lock.being_killed() ==> cpu_lock.wlocked() && cpu_lock.view_ghost() != Some(cpu_id)
            &&& (op is InStep) == (perm is None)
            // A cpu only holds its own kernel-call permission.
            &&& perm is Some ==> perm == Some(cpu_id)
            // Op -> state.
            &&& (op is User || op is Trap) ==> state is Running
            &&& op is Idle ==> state is Idle || (state is Running && cpu_lock.being_killed())
            &&& op is Off ==> state is Off
            // State -> op.
            &&& state is Running ==> op is User || op is Trap || op is InStep || (op is Idle && cpu_lock.being_killed())
            &&& state is Idle ==> op is Idle || op is InStep
            &&& state is Off ==> op is Off || op is InStep
            // Only a processor that exists leaves Off.
            &&& !(op is Off) ==> cpu_present(cpu_id)
        }
}

/// The running-state facts of cpu `cpu_id`.
pub proof fn cpu_op_wf_at(cpu_op: Seq<CpuOpState>, cpu_arr: CpuLockedArray, cpu_id: CpuId)
    requires
        cpu_op_wf(cpu_op, cpu_arr),
        index_valid(NUM_CPUS, cpu_id),
    ensures
        ({
            let cpu_lock = cpu_arr.spec_index(cpu_id).view();
            let state = cpu_lock.view().view().state;
            let perm = cpu_lock.view().kernel_call_perm();
            let op = cpu_op[cpu_id as int];
            &&& op is InStep ==> cpu_lock.wlocked() && cpu_lock.view_ghost() == Some(cpu_id)
            &&& cpu_lock.being_killed() ==> cpu_lock.wlocked() && cpu_lock.view_ghost() != Some(cpu_id)
            &&& (op is InStep) == (perm is None)
            &&& perm is Some ==> perm == Some(cpu_id)
            &&& (op is User || op is Trap) ==> state is Running
            &&& op is Idle ==> state is Idle || (state is Running && cpu_lock.being_killed())
            &&& op is Off ==> state is Off
            &&& state is Running ==> op is User || op is Trap || op is InStep || (op is Idle && cpu_lock.being_killed())
            &&& state is Idle ==> op is Idle || op is InStep
            &&& state is Off ==> op is Off || op is InStep
            &&& !(op is Off) ==> cpu_present(cpu_id)
        }),
{ reveal(cpu_op_wf); }

/// The interrupt hardware and the halt decision of every cpu in `cpu_op` agree with its running state: inside a kernel step
/// the interrupt flag is clear and no halt is decided; in user mode and on the trap path the flag is set and no halt is
/// decided; a cpu that decided to halt has the flag clear and is not halted yet; a halted cpu rests in its idle loop or its
/// Off wait with the flag set. An Idle or Off cpu with the flag clear and no halt decided has not executed the `sti` that
/// precedes its first kernel step (`kernel_k_interrupts_enabled`).
#[verifier::opaque]
pub open spec fn cpu_interrupt_state_wf(cpu_op: CpuOpArray) -> bool {
    let ops = cpu_op.view();
    let interrupts = cpu_op.interrupts();
    let halt_decided = cpu_op.halt_decided();
    &&& interrupts.len() == NUM_CPUS
    &&& halt_decided.len() == NUM_CPUS
    &&& forall|cpu_id: CpuId| #![trigger interrupts[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) ==> {
            let op = ops.spec_index(cpu_id as int);
            &&& op is InStep ==> !interrupts[cpu_id as int].interrupt_flag && !halt_decided[cpu_id as int]
            &&& (op is User || op is Trap) ==> interrupts[cpu_id as int].interrupt_flag && !halt_decided[cpu_id as int]
            &&& halt_decided[cpu_id as int] ==> !interrupts[cpu_id as int].interrupt_flag && !interrupts[cpu_id as int].halted
            &&& interrupts[cpu_id as int].halted ==> interrupts[cpu_id as int].interrupt_flag && (op is Idle || op is Off)
        }
}

/// The interrupt-hardware and halt-decision facts of cpu `cpu_id`.
pub proof fn cpu_interrupt_state_wf_at(cpu_op: CpuOpArray, cpu_id: CpuId)
    requires
        cpu_interrupt_state_wf(cpu_op),
        index_valid(NUM_CPUS, cpu_id),
    ensures
        cpu_op.interrupts().len() == NUM_CPUS,
        cpu_op.halt_decided().len() == NUM_CPUS,
        cpu_op.view()[cpu_id as int] is InStep ==> !cpu_op.interrupts()[cpu_id as int].interrupt_flag && !cpu_op.halt_decided()[cpu_id as int],
        (cpu_op.view()[cpu_id as int] is User || cpu_op.view()[cpu_id as int] is Trap) ==> cpu_op.interrupts()[cpu_id as int].interrupt_flag && !cpu_op.halt_decided()[cpu_id as int],
        cpu_op.halt_decided()[cpu_id as int] ==> !cpu_op.interrupts()[cpu_id as int].interrupt_flag && !cpu_op.interrupts()[cpu_id as int].halted,
        cpu_op.interrupts()[cpu_id as int].halted ==> cpu_op.interrupts()[cpu_id as int].interrupt_flag && (cpu_op.view()[cpu_id as int] is Idle || cpu_op.view()[cpu_id as int] is Off),
{ reveal(cpu_interrupt_state_wf); }

/// Cpu `cpu_id` is halting: it is halted, or its last kernel step decided to halt and its `sti; hlt` comes next.
pub open spec fn cpu_halting(cpu_op: CpuOpArray, cpu_id: CpuId) -> bool {
    cpu_op.interrupts()[cpu_id as int].halted || cpu_op.halt_decided()[cpu_id as int]
}

/// Cpu `cpu_id` is halting and no vector is pending to end the halt or keep it from happening.
pub open spec fn cpu_halting_with_no_vector_pending(cpu_op: CpuOpArray, cpu_id: CpuId) -> bool {
    cpu_halting(cpu_op, cpu_id) && cpu_op.interrupts()[cpu_id as int].pending.is_empty()
}

/// Every Idle cpu that is halting (halted, or decided to halt) with no vector pending has an empty run queue in the
/// scheduler of the container that owns it: its own shard holds no thread. Not covered, because each looks again on its own
/// or is woken: an Idle cpu inside a kernel step or awake (its next idle-loop iteration looks at its shard), and a halting
/// cpu with a vector pending (the vector ends or prevents the halt). Not covered at all: a thread on another shard
/// (stealable, or orphaned), which the rebalance and orphan pulls find in an idle-loop iteration of a cpu of the container;
/// in the timer build a halted cpu runs one after its next tick at the latest (a cpu that runs a thread pulls only from an
/// orphan shard, on every `ORPHAN_PULL_TICKS`-th tick), in the `no-timer` build a halted cpu does not resume for such a
/// thread (TrustedBase §6.7).
#[verifier::opaque]
pub open spec fn own_shard_empty_while_halting(cpu_op: CpuOpArray, cpu_arr: CpuLockedArray, sched_mp: SchedulerUnLockedMap) -> bool {
    forall|sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId|
        #![trigger sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id), cpu_op.interrupts()[cpu_id as int]]
        sched_mp.dom().contains(sched_ptr) && index_valid(NUM_CPUS, cpu_id)
            && sched_mp.spec_index(sched_ptr).owning_ctn == cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            && cpu_op.view()[cpu_id as int] is Idle && cpu_halting_with_no_vector_pending(cpu_op, cpu_id)
            ==> sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() == 0
}

/// Idle cpu `cpu_id`, halting with no vector pending, has an empty run queue in scheduler `sched_ptr` of its container.
pub proof fn own_shard_empty_while_halting_at(cpu_op: CpuOpArray, cpu_arr: CpuLockedArray, sched_mp: SchedulerUnLockedMap, sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId)
    requires
        own_shard_empty_while_halting(cpu_op, cpu_arr, sched_mp),
        sched_mp.dom().contains(sched_ptr),
        index_valid(NUM_CPUS, cpu_id),
        sched_mp.spec_index(sched_ptr).owning_ctn == cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        cpu_op.view()[cpu_id as int] is Idle,
        cpu_halting_with_no_vector_pending(cpu_op, cpu_id),
    ensures sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() == 0,
{ reveal(own_shard_empty_while_halting); }

/// The own shard of cpu `cpu_id` is empty and it has no offline request: shard `cpu_id` of the scheduler of the
/// container that owns it is empty, and no offline request table has its bit set. What `cpu_halt_check` checks before
/// the cpu leaves its step with its halt decided.
pub open spec fn own_shard_empty_and_no_offline_request(cpu_arr: CpuLockedArray, sched_mp: SchedulerUnLockedMap, cpu_offline_mp: CpuOfflineFlagsUnLockedMap, cpu_id: CpuId) -> bool {
    &&& forall|sched_ptr: RwLockSchedulerPtr| #![trigger sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id)]
        sched_mp.dom().contains(sched_ptr) && sched_mp.spec_index(sched_ptr).owning_ctn == cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            ==> sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() == 0
    &&& forall|flags_ptr: RwLockCpuOfflineFlagsPtr| #![trigger cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id)]
        cpu_offline_mp.dom().contains(flags_ptr) ==> !cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested
}

/// No cpu that is halting (halted, or decided to halt) with no vector pending has its request bit set in any offline
/// request table (a set bit lies in the table of the container that owns the cpu, `cpu_offline_flags_wf`). Not covered,
/// because it looks on its own: a cpu inside a kernel step or awake, which checks its bit in its next idle-loop iteration,
/// or, while it runs a thread, on that thread's next entry into the kernel through a path that schedules.
#[verifier::opaque]
pub open spec fn offline_requests_clear_while_halting(cpu_op: CpuOpArray, cpu_offline_mp: CpuOfflineFlagsUnLockedMap) -> bool {
    forall|flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId|
        #![trigger cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id), cpu_op.interrupts()[cpu_id as int]]
        cpu_offline_mp.dom().contains(flags_ptr) && index_valid(NUM_CPUS, cpu_id) && cpu_halting_with_no_vector_pending(cpu_op, cpu_id)
            ==> !cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested
}

/// Cpu `cpu_id`, halting with no vector pending, has its request bit clear in table `flags_ptr`.
pub proof fn offline_requests_clear_while_halting_at(cpu_op: CpuOpArray, cpu_offline_mp: CpuOfflineFlagsUnLockedMap, flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId)
    requires
        offline_requests_clear_while_halting(cpu_op, cpu_offline_mp),
        cpu_offline_mp.dom().contains(flags_ptr),
        index_valid(NUM_CPUS, cpu_id),
        cpu_halting_with_no_vector_pending(cpu_op, cpu_id),
    ensures !cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested,
{ reveal(offline_requests_clear_while_halting); }

/// A cpu inside a kernel step or Off has an empty store buffer: the LOCKed instruction that granted its own cpu lock
/// drained it, and it issues no user store until it leaves the step.
#[verifier::opaque]
pub open spec fn store_buffers_empty_in_step_or_off(cpu_op: CpuOpArray) -> bool {
    forall|cpu_id: CpuId| #![trigger cpu_op.store_buffer(cpu_id)]
        index_valid(NUM_CPUS, cpu_id) && (cpu_op.view().spec_index(cpu_id as int) is InStep || cpu_op.view().spec_index(cpu_id as int) is Off) ==> cpu_op.store_buffer(cpu_id) == Set::<PendingStore>::empty()
}

/// The store buffer of cpu `cpu_id` is empty while the cpu is inside a kernel step or Off.
pub proof fn store_buffers_empty_in_step_or_off_at(cpu_op: CpuOpArray, cpu_id: CpuId)
    requires
        store_buffers_empty_in_step_or_off(cpu_op),
        index_valid(NUM_CPUS, cpu_id),
    ensures (cpu_op.view()[cpu_id as int] is InStep || cpu_op.view()[cpu_id as int] is Off) ==> cpu_op.store_buffer(cpu_id) == Set::<PendingStore>::empty(),
{ reveal(store_buffers_empty_in_step_or_off); }
}
