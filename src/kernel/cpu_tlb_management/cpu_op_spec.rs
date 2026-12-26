use vstd::prelude::*;
use crate::*;

verus! {
/// Every cpu's running state agrees with its scheduling state, its lock, and where its kernel-call permission sits: a cpu
/// is inside a kernel step exactly when its permission has left the cpu object, and then it write-holds its own lock; a
/// cpu is marked for a kill only while another cpu write-holds it.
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
        }),
{ reveal(cpu_op_wf); }

/// The interrupt hardware of every cpu in `cpu_op` agrees with its running state: a cpu inside a kernel step runs with its
/// interrupt flag clear; outside a step the flag is clear only on an Idle or Off cpu that left its last step with it clear
/// and has not yet executed `sti; hlt`; a halted cpu rests in its idle loop or its Off wait with the flag set.
#[verifier::opaque]
pub open spec fn cpu_interrupt_state_wf(cpu_op: CpuOpArray) -> bool {
    let ops = cpu_op.view();
    let irq = cpu_op.irq();
    &&& irq.len() == NUM_CPUS
    &&& forall|cpu_id: CpuId| #![trigger irq[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) ==> {
            let op = ops.spec_index(cpu_id as int);
            &&& op is InStep ==> !irq[cpu_id as int].interrupts_on
            &&& !irq[cpu_id as int].interrupts_on ==> op is InStep || op is Idle || op is Off
            &&& irq[cpu_id as int].halted ==> irq[cpu_id as int].interrupts_on && (op is Idle || op is Off)
        }
}

/// The interrupt-hardware facts of cpu `cpu_id`.
pub proof fn cpu_interrupt_state_wf_at(cpu_op: CpuOpArray, cpu_id: CpuId)
    requires
        cpu_interrupt_state_wf(cpu_op),
        index_valid(NUM_CPUS, cpu_id),
    ensures
        cpu_op.irq().len() == NUM_CPUS,
        cpu_op.view()[cpu_id as int] is InStep ==> !cpu_op.irq()[cpu_id as int].interrupts_on,
        !cpu_op.irq()[cpu_id as int].interrupts_on ==> cpu_op.view()[cpu_id as int] is InStep || cpu_op.view()[cpu_id as int] is Idle || cpu_op.view()[cpu_id as int] is Off,
        cpu_op.irq()[cpu_id as int].halted ==> cpu_op.irq()[cpu_id as int].interrupts_on && (cpu_op.view()[cpu_id as int] is Idle || cpu_op.view()[cpu_id as int] is Off),
{ reveal(cpu_interrupt_state_wf); }

/// A cpu inside a kernel step or Off has an empty store buffer: the LOCKed instruction that granted its own cpu lock drained
/// it, and it issues no user store until it leaves the step.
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
