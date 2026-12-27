use vstd::prelude::*;
use crate::*;
use crate::kernel::*;

verus! {
/// Every cpu halting with no vector pending in `post` was so in `pre`, and has the same running state.
pub open spec fn halting_cpus_were_halting_in_same_op(pre: CpuOpArray, post: CpuOpArray) -> bool {
    forall|cpu_id: CpuId| #![trigger post.interrupts()[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) && cpu_halting_with_no_vector_pending(post, cpu_id)
            ==> cpu_halting_with_no_vector_pending(pre, cpu_id) && post.view()[cpu_id as int] == pre.view()[cpu_id as int]
}

/// Shard `cpu_id` of a scheduler in `post` is nonempty only if that scheduler was in `pre`, with the same owning container,
/// and the shard was nonempty there.
pub open spec fn nonempty_shards_were_nonempty_under_same_owner(pre: SchedulerUnLockedMap, post: SchedulerUnLockedMap, cpu_id: CpuId) -> bool {
    forall|sched_ptr: RwLockSchedulerPtr| #![trigger post.spec_index(sched_ptr).shards.spec_index(cpu_id)]
        post.dom().contains(sched_ptr) && post.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0 ==> {
            &&& pre.dom().contains(sched_ptr)
            &&& pre.spec_index(sched_ptr).owning_ctn == post.spec_index(sched_ptr).owning_ctn
            &&& pre.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0
        }
}

/// The request bit of `cpu_id` is set in a table of `post` only if it was set there in `pre`.
pub open spec fn no_offline_request_newly_set(pre: CpuOfflineFlagsUnLockedMap, post: CpuOfflineFlagsUnLockedMap, cpu_id: CpuId) -> bool {
    forall|flags_ptr: RwLockCpuOfflineFlagsPtr| #![trigger post.spec_index(flags_ptr).flags.spec_index(cpu_id)]
        post.dom().contains(flags_ptr) && post.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested
            ==> pre.dom().contains(flags_ptr) && pre.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested
}

/// The two halting invariants of `inv()` carry over to `post` when every cpu halting with no vector pending in `post` was
/// so in `pre`, in the same running state, and has, when Idle, the same owning container and no shard of its newly
/// nonempty, and no request bit of its newly set.
pub proof fn no_new_work_for_halting_cpus_implies_halting_invariants_preserved(pre: KernelK, post: KernelK)
    requires
        own_shard_empty_while_halting(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        offline_requests_clear_while_halting(pre.cpu_op.view(), pre.cpu_offline_mp),
        halting_cpus_were_halting_in_same_op(pre.cpu_op.view(), post.cpu_op.view()),
        forall|cpu_id: CpuId| #![trigger post.cpu_op.view().interrupts()[cpu_id as int]]
            index_valid(NUM_CPUS, cpu_id) && cpu_halting_with_no_vector_pending(post.cpu_op.view(), cpu_id) ==> {
                &&& post.cpu_op.view().view()[cpu_id as int] is Idle ==> {
                    &&& post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
                    &&& nonempty_shards_were_nonempty_under_same_owner(pre.sched_mp, post.sched_mp, cpu_id)
                }
                &&& no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id)
            },
    ensures
        own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp),
{
    reveal(own_shard_empty_while_halting);
    reveal(offline_requests_clear_while_halting);
    assert forall|sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId|
        post.sched_mp.dom().contains(sched_ptr) && index_valid(NUM_CPUS, cpu_id)
            && post.sched_mp.spec_index(sched_ptr).owning_ctn == post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            && post.cpu_op.view().view()[cpu_id as int] is Idle && cpu_halting_with_no_vector_pending(post.cpu_op.view(), cpu_id)
        implies post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() == 0 by {
        assert(cpu_halting_with_no_vector_pending(pre.cpu_op.view(), cpu_id) && post.cpu_op.view().view()[cpu_id as int] == pre.cpu_op.view().view()[cpu_id as int]);
        if post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0 {
            assert(pre.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0);
        }
    }
    assert forall|flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId|
        post.cpu_offline_mp.dom().contains(flags_ptr) && index_valid(NUM_CPUS, cpu_id) && cpu_halting_with_no_vector_pending(post.cpu_op.view(), cpu_id)
        implies !post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested by {
        assert(cpu_halting_with_no_vector_pending(pre.cpu_op.view(), cpu_id));
        if post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested {
            assert(pre.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested);
        }
    }
}

/// The halting invariants carry over when the halting cpus, their owners, the schedulers and the offline request tables
/// are as before (the interrupt state of a cpu inside a kernel step, or of a cpu that just received a vector, may
/// differ).
pub proof fn halting_cpus_and_their_work_unchanged_implies_halting_invariants_preserved(pre: KernelK, post: KernelK)
    requires
        own_shard_empty_while_halting(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        offline_requests_clear_while_halting(pre.cpu_op.view(), pre.cpu_offline_mp),
        halting_cpus_were_halting_in_same_op(pre.cpu_op.view(), post.cpu_op.view()),
        forall|cpu_id: CpuId| #![trigger post.cpu_arr.spec_index(cpu_id)]
            index_valid(NUM_CPUS, cpu_id) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        scheduler_invariant_fields_unchanged(pre.sched_mp, post.sched_mp),
        cpu_offline_flags_invariant_fields_unchanged(pre.cpu_offline_mp, post.cpu_offline_mp),
    ensures
        own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp),
{
    assert forall|cpu_id: CpuId| #![trigger post.cpu_op.view().interrupts()[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) && cpu_halting_with_no_vector_pending(post.cpu_op.view(), cpu_id) implies {
            &&& post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            &&& nonempty_shards_were_nonempty_under_same_owner(pre.sched_mp, post.sched_mp, cpu_id)
            &&& no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id)
        } by {
        assert(post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn);
        assert forall|sched_ptr: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id)]
            post.sched_mp.dom().contains(sched_ptr) && post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0 implies {
                &&& pre.sched_mp.dom().contains(sched_ptr)
                &&& pre.sched_mp.spec_index(sched_ptr).owning_ctn == post.sched_mp.spec_index(sched_ptr).owning_ctn
                &&& pre.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0
            } by {
            assert(pre.sched_mp.dom().contains(sched_ptr));
            assert(post.sched_mp.spec_index(sched_ptr).shard(cpu_id) == pre.sched_mp.spec_index(sched_ptr).shard(cpu_id));
        }
        assert forall|flags_ptr: RwLockCpuOfflineFlagsPtr| #![trigger post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id)]
            post.cpu_offline_mp.dom().contains(flags_ptr) && post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested
            implies pre.cpu_offline_mp.dom().contains(flags_ptr) && pre.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested by {
            assert(pre.cpu_offline_mp.dom().contains(flags_ptr));
            assert(post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view() == pre.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view());
        }
    }
    no_new_work_for_halting_cpus_implies_halting_invariants_preserved(pre, post);
}

/// With the running states, the interrupt states and the halt decisions unchanged, every cpu is halting exactly as before.
pub proof fn cpu_op_unchanged_implies_halting_cpus_were_halting_in_same_op(pre: CpuOpArray, post: CpuOpArray)
    requires
        post.view() == pre.view(),
        post.interrupts() == pre.interrupts(),
        post.halt_decided() == pre.halt_decided(),
    ensures halting_cpus_were_halting_in_same_op(pre, post),
{}

/// With only the halt of cpu `cpu_id` ended (a remote flush's NMI), no cpu is newly halting.
pub proof fn halt_ended_implies_halting_cpus_were_halting_in_same_op(pre: CpuOpArray, post: CpuOpArray, cpu_id: CpuId)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.interrupts().len() == NUM_CPUS,
        post.view() == pre.view(),
        post.halt_decided() == pre.halt_decided(),
        post.interrupts() == pre.interrupts().update(cpu_id as int, CpuInterruptState { halted: false, ..pre.interrupts()[cpu_id as int] }),
    ensures halting_cpus_were_halting_in_same_op(pre, post),
{}

/// The halting invariants after the own cpu `cpu_id` leaves its kernel step (`wunlock_own_cpu_eof`). Without a halt decision
/// it is not halting: it is not halted (it was inside the step) and decided nothing. With one (`for_halt`) it is halting:
/// as an Off cpu it has no request bit (`cpu_offline_flags_wf`) and its run queues do not count; as an Idle cpu its own
/// shard is empty and it has no offline request, which the caller checked (`own_shard_empty_and_no_offline_request`).
pub proof fn own_cpu_step_exit_implies_halting_invariants(pre: KernelK, post: KernelK, cpu_id: CpuId, for_halt: bool)
    requires
        own_shard_empty_while_halting(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        offline_requests_clear_while_halting(pre.cpu_op.view(), pre.cpu_offline_mp),
        cpu_interrupt_state_wf(pre.cpu_op.view()),
        cpu_offline_flags_wf(pre.cpu_offline_mp, pre.cpu_arr),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        pre.cpu_op.view().view().len() == NUM_CPUS,
        for_halt ==> !(pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running),
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(pre.cpu_arr.spec_index(cpu_id).view().view().view().state)),
        post.cpu_op.view().interrupts() == if for_halt { pre.cpu_op.view().interrupts() } else {
            pre.cpu_op.view().interrupts().update(cpu_id as int, CpuInterruptState { interrupt_flag: true, ..pre.cpu_op.view().interrupts()[cpu_id as int] })
        },
        post.cpu_op.view().halt_decided() == if for_halt { pre.cpu_op.view().halt_decided().update(cpu_id as int, true) } else { pre.cpu_op.view().halt_decided() },
        forall|any_cpu_id: CpuId| #![trigger post.cpu_arr.spec_index(any_cpu_id)]
            index_valid(NUM_CPUS, any_cpu_id) ==> post.cpu_arr.spec_index(any_cpu_id).view().view().view() == pre.cpu_arr.spec_index(any_cpu_id).view().view().view(),
        post.sched_mp == pre.sched_mp,
        post.cpu_offline_mp == pre.cpu_offline_mp,
        for_halt && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Idle ==> own_shard_empty_and_no_offline_request(pre.cpu_arr, pre.sched_mp, pre.cpu_offline_mp, cpu_id),
    ensures
        own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    reveal(own_shard_empty_while_halting);
    reveal(offline_requests_clear_while_halting);
    reveal(cpu_offline_flags_wf);
    let state = pre.cpu_arr.spec_index(cpu_id).view().view().view().state;
    assert forall|sched_ptr: RwLockSchedulerPtr, c: CpuId|
        post.sched_mp.dom().contains(sched_ptr) && index_valid(NUM_CPUS, c)
            && post.sched_mp.spec_index(sched_ptr).owning_ctn == post.cpu_arr.spec_index(c).view().view().view().owning_ctn
            && post.cpu_op.view().view()[c as int] is Idle && cpu_halting_with_no_vector_pending(post.cpu_op.view(), c)
        implies post.sched_mp.spec_index(sched_ptr).shard(c).queue.view().len() == 0 by {
        if c != cpu_id {
            assert(pre.cpu_op.view().interrupts()[c as int] == post.cpu_op.view().interrupts()[c as int]);
            assert(pre.cpu_op.view().halt_decided()[c as int] == post.cpu_op.view().halt_decided()[c as int]);
            assert(cpu_halting_with_no_vector_pending(pre.cpu_op.view(), c));
        } else {
            assert(for_halt);
            assert(state is Idle);
        }
    }
    assert forall|flags_ptr: RwLockCpuOfflineFlagsPtr, c: CpuId|
        post.cpu_offline_mp.dom().contains(flags_ptr) && index_valid(NUM_CPUS, c) && cpu_halting_with_no_vector_pending(post.cpu_op.view(), c)
        implies !post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(c).view().view().requested by {
        if c != cpu_id {
            assert(pre.cpu_op.view().interrupts()[c as int] == post.cpu_op.view().interrupts()[c as int]);
            assert(pre.cpu_op.view().halt_decided()[c as int] == post.cpu_op.view().halt_decided()[c as int]);
            assert(cpu_halting_with_no_vector_pending(pre.cpu_op.view(), c));
        } else {
            assert(for_halt);
            assert(state is Idle || state is Off);
        }
    }
}

/// The own shard of cpu `cpu_id` of container `ctn_ptr` is empty and it has no offline request when its shard in the
/// container's scheduler is empty and its bit in the container's offline request table is clear: no other scheduler
/// belongs to the container (`container_scheduler_wf`), and a set bit lies only in the table of the cpu's container
/// (`cpu_offline_flags_wf`).
pub proof fn own_cells_clear_implies_own_shard_empty_and_no_offline_request(k: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr)
    requires
        k.inv(),
        index_valid(NUM_CPUS, cpu_id),
        k.ctn_mp.dom().contains(ctn_ptr),
        k.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        scheduler_shards_of(k.sched_mp.spec_index(k.ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr))[cpu_id as int].len() == 0,
        !cpu_offline_requests_of(k.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(ctn_ptr)))[cpu_id as int],
    ensures
        own_shard_empty_and_no_offline_request(k.cpu_arr, k.sched_mp, k.cpu_offline_mp, cpu_id),
{
    reveal(container_scheduler_wf);
    reveal(cpu_offline_flags_wf);
    reveal(container_cpu_offline_flags_wf);
    reveal(scheduler_shards_of);
    reveal(cpu_offline_requests_of);
    let sched_ptr = k.ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr;
    assert forall|s: RwLockSchedulerPtr| #![trigger k.sched_mp.spec_index(s).shards.spec_index(cpu_id)]
        k.sched_mp.dom().contains(s) && k.sched_mp.spec_index(s).owning_ctn == ctn_ptr
        implies k.sched_mp.spec_index(s).shard(cpu_id).queue.view().len() == 0 by {
        assert(k.sched_mp.dom().contains(s));
        assert(s == sched_ptr);
    }
    assert forall|f: RwLockCpuOfflineFlagsPtr| #![trigger k.cpu_offline_mp.spec_index(f).flags.spec_index(cpu_id)]
        k.cpu_offline_mp.dom().contains(f) implies !k.cpu_offline_mp.spec_index(f).flags.spec_index(cpu_id).view().view().requested by {
        if k.cpu_offline_mp.spec_index(f).flags.spec_index(cpu_id).view().view().requested {
            assert(k.cpu_offline_mp.dom().contains(f));
            assert(k.cpu_offline_mp.spec_index(f).owning_ctn.view() == ctn_ptr);
            assert(f == cpu_offline_flags_ptr(ctn_ptr));
        }
    }
}

/// The halting invariants carry over a section that changes shards `shard_a` and `shard_b` of scheduler `sched_ptr` and
/// nothing else they read, apart from cpu entries that keep their owning container: each changed shard does not grow, or
/// its cpu is not an Idle cpu halting with no vector pending (it is inside a kernel step, awake, not Idle, or a vector is
/// pending for it).
pub proof fn two_shards_grow_only_for_cpus_not_halting_implies_halting_invariants_preserved(pre: KernelK, post: KernelK, sched_ptr: RwLockSchedulerPtr, shard_a: CpuId, shard_b: CpuId)
    requires
        own_shard_empty_while_halting(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        offline_requests_clear_while_halting(pre.cpu_op.view(), pre.cpu_offline_mp),
        index_valid(NUM_CPUS, shard_a),
        index_valid(NUM_CPUS, shard_b),
        post.cpu_op == pre.cpu_op,
        post.cpu_offline_mp == pre.cpu_offline_mp,
        forall|c: CpuId| #![trigger post.cpu_arr.spec_index(c)]
            index_valid(NUM_CPUS, c) ==> post.cpu_arr.spec_index(c).view().view().view().owning_ctn == pre.cpu_arr.spec_index(c).view().view().view().owning_ctn,
        post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr),
        post.sched_mp.spec_index(sched_ptr).owning_ctn == pre.sched_mp.spec_index(sched_ptr).owning_ctn,
        forall|c: CpuId| #![trigger post.sched_mp.spec_index(sched_ptr).shards.spec_index(c)]
            index_valid(NUM_CPUS, c) && c != shard_a && c != shard_b ==> post.sched_mp.spec_index(sched_ptr).shards.spec_index(c) == pre.sched_mp.spec_index(sched_ptr).shards.spec_index(c),
        !(pre.cpu_op.view().view()[shard_a as int] is Idle && cpu_halting_with_no_vector_pending(pre.cpu_op.view(), shard_a))
            || post.sched_mp.spec_index(sched_ptr).shard(shard_a).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_a).queue.view().len(),
        !(pre.cpu_op.view().view()[shard_b as int] is Idle && cpu_halting_with_no_vector_pending(pre.cpu_op.view(), shard_b))
            || post.sched_mp.spec_index(sched_ptr).shard(shard_b).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_b).queue.view().len(),
    ensures
        own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp),
{
    cpu_op_unchanged_implies_halting_cpus_were_halting_in_same_op(pre.cpu_op.view(), post.cpu_op.view());
    wake_raised_and_two_shards_grow_only_for_cpus_not_halting_implies_halting_invariants_preserved(pre, post, sched_ptr, shard_a, shard_b);
}

/// `two_shards_grow_only_for_cpus_not_halting_implies_halting_invariants_preserved` when the section may also have raised
/// vectors: every cpu halting with no vector pending afterwards was so before, and each changed shard's cpu is afterwards
/// not an Idle cpu halting with no vector pending (an absent cpu is Off), or the shard did not grow.
pub proof fn wake_raised_and_two_shards_grow_only_for_cpus_not_halting_implies_halting_invariants_preserved(pre: KernelK, post: KernelK, sched_ptr: RwLockSchedulerPtr, shard_a: CpuId, shard_b: CpuId)
    requires
        own_shard_empty_while_halting(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        offline_requests_clear_while_halting(pre.cpu_op.view(), pre.cpu_offline_mp),
        index_valid(NUM_CPUS, shard_a),
        index_valid(NUM_CPUS, shard_b),
        halting_cpus_were_halting_in_same_op(pre.cpu_op.view(), post.cpu_op.view()),
        post.cpu_offline_mp == pre.cpu_offline_mp,
        forall|c: CpuId| #![trigger post.cpu_arr.spec_index(c)]
            index_valid(NUM_CPUS, c) && post.cpu_op.view().view()[c as int] is Idle && cpu_halting_with_no_vector_pending(post.cpu_op.view(), c)
                ==> post.cpu_arr.spec_index(c).view().view().view().owning_ctn == pre.cpu_arr.spec_index(c).view().view().view().owning_ctn,
        post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr),
        post.sched_mp.spec_index(sched_ptr).owning_ctn == pre.sched_mp.spec_index(sched_ptr).owning_ctn,
        forall|c: CpuId| #![trigger post.sched_mp.spec_index(sched_ptr).shards.spec_index(c)]
            index_valid(NUM_CPUS, c) && c != shard_a && c != shard_b ==> post.sched_mp.spec_index(sched_ptr).shards.spec_index(c) == pre.sched_mp.spec_index(sched_ptr).shards.spec_index(c),
        !(post.cpu_op.view().view()[shard_a as int] is Idle && cpu_halting_with_no_vector_pending(post.cpu_op.view(), shard_a))
            || post.sched_mp.spec_index(sched_ptr).shard(shard_a).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_a).queue.view().len(),
        !(post.cpu_op.view().view()[shard_b as int] is Idle && cpu_halting_with_no_vector_pending(post.cpu_op.view(), shard_b))
            || post.sched_mp.spec_index(sched_ptr).shard(shard_b).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_b).queue.view().len(),
    ensures
        own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp),
{
    assert forall|cpu_id: CpuId| #![trigger post.cpu_op.view().interrupts()[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) && cpu_halting_with_no_vector_pending(post.cpu_op.view(), cpu_id) implies {
            &&& post.cpu_op.view().view()[cpu_id as int] is Idle ==> {
                &&& post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
                &&& nonempty_shards_were_nonempty_under_same_owner(pre.sched_mp, post.sched_mp, cpu_id)
            }
            &&& no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id)
        } by {
        if post.cpu_op.view().view()[cpu_id as int] is Idle {
            assert(post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn);
            assert forall|s: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(s).shards.spec_index(cpu_id)]
                post.sched_mp.dom().contains(s) && post.sched_mp.spec_index(s).shard(cpu_id).queue.view().len() > 0 implies {
                    &&& pre.sched_mp.dom().contains(s)
                    &&& pre.sched_mp.spec_index(s).owning_ctn == post.sched_mp.spec_index(s).owning_ctn
                    &&& pre.sched_mp.spec_index(s).shard(cpu_id).queue.view().len() > 0
                } by {
                assert(pre.sched_mp.dom().contains(s));
                if s == sched_ptr && cpu_id != shard_a && cpu_id != shard_b {
                    assert(post.sched_mp.spec_index(s).shards.spec_index(cpu_id) == pre.sched_mp.spec_index(s).shards.spec_index(cpu_id));
                }
            }
        }
    }
    no_new_work_for_halting_cpus_implies_halting_invariants_preserved(pre, post);
}

/// `two_shards_grow_only_for_cpus_not_halting_implies_halting_invariants_preserved` for one changed shard.
pub proof fn one_shard_grows_only_for_cpu_not_halting_implies_halting_invariants_preserved(pre: KernelK, post: KernelK, sched_ptr: RwLockSchedulerPtr, shard_cpu: CpuId)
    requires
        own_shard_empty_while_halting(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        offline_requests_clear_while_halting(pre.cpu_op.view(), pre.cpu_offline_mp),
        index_valid(NUM_CPUS, shard_cpu),
        post.cpu_op == pre.cpu_op,
        post.cpu_offline_mp == pre.cpu_offline_mp,
        forall|c: CpuId| #![trigger post.cpu_arr.spec_index(c)]
            index_valid(NUM_CPUS, c) ==> post.cpu_arr.spec_index(c).view().view().view().owning_ctn == pre.cpu_arr.spec_index(c).view().view().view().owning_ctn,
        post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr),
        post.sched_mp.spec_index(sched_ptr).owning_ctn == pre.sched_mp.spec_index(sched_ptr).owning_ctn,
        post.sched_mp.spec_index(sched_ptr).shards.entries_unchanged_except(&pre.sched_mp.spec_index(sched_ptr).shards, shard_cpu),
        !(pre.cpu_op.view().view()[shard_cpu as int] is Idle && cpu_halting_with_no_vector_pending(pre.cpu_op.view(), shard_cpu))
            || post.sched_mp.spec_index(sched_ptr).shard(shard_cpu).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_cpu).queue.view().len(),
    ensures
        own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp),
{
    two_shards_grow_only_for_cpus_not_halting_implies_halting_invariants_preserved(pre, post, sched_ptr, shard_cpu, shard_cpu);
}

/// The halting invariants carry over a section that changes the entry, run queues and request bits of cpu `local` (the
/// own cpu inside its step, or a cpu it moves): `local` is afterwards not halting with no vector pending, or it is not Idle
/// and gained no request bit; every other cpu keeps its owning container, gains no run queue and no request bit, and is
/// halting with no vector pending only if it was before.
pub proof fn own_cpu_section_implies_halting_invariants_preserved(pre: KernelK, post: KernelK, local: CpuId)
    requires
        own_shard_empty_while_halting(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        offline_requests_clear_while_halting(pre.cpu_op.view(), pre.cpu_offline_mp),
        index_valid(NUM_CPUS, local),
        halting_cpus_were_halting_in_same_op(pre.cpu_op.view(), post.cpu_op.view()),
        cpu_halting_with_no_vector_pending(post.cpu_op.view(), local) ==> !(post.cpu_op.view().view()[local as int] is Idle)
            && no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, local),
        forall|c: CpuId| #![trigger post.cpu_arr.spec_index(c)]
            index_valid(NUM_CPUS, c) && c != local ==> post.cpu_arr.spec_index(c).view().view().view().owning_ctn == pre.cpu_arr.spec_index(c).view().view().view().owning_ctn,
        forall|c: CpuId| #![trigger nonempty_shards_were_nonempty_under_same_owner(pre.sched_mp, post.sched_mp, c)]
            index_valid(NUM_CPUS, c) && c != local ==> nonempty_shards_were_nonempty_under_same_owner(pre.sched_mp, post.sched_mp, c),
        forall|c: CpuId| #![trigger no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, c)]
            index_valid(NUM_CPUS, c) && c != local ==> no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, c),
    ensures
        own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp),
{
    assert forall|cpu_id: CpuId| #![trigger post.cpu_op.view().interrupts()[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) && cpu_halting_with_no_vector_pending(post.cpu_op.view(), cpu_id) implies {
            &&& post.cpu_op.view().view()[cpu_id as int] is Idle ==> {
                &&& post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
                &&& nonempty_shards_were_nonempty_under_same_owner(pre.sched_mp, post.sched_mp, cpu_id)
            }
            &&& no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id)
        } by {
        if cpu_id != local {
            assert(post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn);
            assert(nonempty_shards_were_nonempty_under_same_owner(pre.sched_mp, post.sched_mp, cpu_id));
            assert(no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id));
        }
    }
    no_new_work_for_halting_cpus_implies_halting_invariants_preserved(pre, post);
}

/// A scheduler map changed only in shard `changed_cpu` of scheduler `sched_ptr`, which keeps its container, gains no run
/// queue on any other shard.
pub proof fn scheduler_changed_in_one_shard_implies_no_other_shard_newly_nonempty(pre: SchedulerUnLockedMap, post: SchedulerUnLockedMap, sched_ptr: RwLockSchedulerPtr, changed_cpu: CpuId)
    requires
        post.unchanged_except(&pre, sched_ptr),
        post.spec_index(sched_ptr).owning_ctn == pre.spec_index(sched_ptr).owning_ctn,
        post.spec_index(sched_ptr).shards.entries_unchanged_except(&pre.spec_index(sched_ptr).shards, changed_cpu),
    ensures
        forall|c: CpuId| #![trigger nonempty_shards_were_nonempty_under_same_owner(pre, post, c)]
            index_valid(NUM_CPUS, c) && c != changed_cpu ==> nonempty_shards_were_nonempty_under_same_owner(pre, post, c),
{
    assert forall|c: CpuId| #![trigger nonempty_shards_were_nonempty_under_same_owner(pre, post, c)]
        index_valid(NUM_CPUS, c) && c != changed_cpu implies nonempty_shards_were_nonempty_under_same_owner(pre, post, c) by {
        assert forall|s: RwLockSchedulerPtr| #![trigger post.spec_index(s).shards.spec_index(c)]
            post.dom().contains(s) && post.spec_index(s).shard(c).queue.view().len() > 0 implies {
                &&& pre.dom().contains(s)
                &&& pre.spec_index(s).owning_ctn == post.spec_index(s).owning_ctn
                &&& pre.spec_index(s).shard(c).queue.view().len() > 0
            } by {
            assert(pre.dom().contains(s));
            if s == sched_ptr { assert(post.spec_index(s).shards.spec_index(c) == pre.spec_index(s).shards.spec_index(c)); }
        }
    }
}

/// An offline request map changed only in cell `changed_cpu` of table `flags_ptr` sets no request bit of another cpu.
pub proof fn offline_table_changed_in_one_cell_implies_no_other_request_newly_set(pre: CpuOfflineFlagsUnLockedMap, post: CpuOfflineFlagsUnLockedMap, flags_ptr: RwLockCpuOfflineFlagsPtr, changed_cpu: CpuId)
    requires
        post.unchanged_except(&pre, flags_ptr),
        post.spec_index(flags_ptr).flags.entries_unchanged_except(&pre.spec_index(flags_ptr).flags, changed_cpu),
    ensures
        forall|c: CpuId| #![trigger no_offline_request_newly_set(pre, post, c)]
            index_valid(NUM_CPUS, c) && c != changed_cpu ==> no_offline_request_newly_set(pre, post, c),
{
    assert forall|c: CpuId| #![trigger no_offline_request_newly_set(pre, post, c)]
        index_valid(NUM_CPUS, c) && c != changed_cpu implies no_offline_request_newly_set(pre, post, c) by {
        assert forall|f: RwLockCpuOfflineFlagsPtr| #![trigger post.spec_index(f).flags.spec_index(c)]
            post.dom().contains(f) && post.spec_index(f).flags.spec_index(c).view().view().requested
            implies pre.dom().contains(f) && pre.spec_index(f).flags.spec_index(c).view().view().requested by {
            assert(pre.dom().contains(f));
            if f == flags_ptr { assert(post.spec_index(f).flags.spec_index(c) == pre.spec_index(f).flags.spec_index(c)); }
        }
    }
}

/// The halting invariants carry over a section that changes only cell `cpu_id` of offline request table `flags_ptr`
/// among what they read: the bit is clear afterwards, or the cpu is not halting with no vector pending.
pub proof fn request_bit_set_only_for_cpu_not_halting_implies_halting_invariants_preserved(pre: KernelK, post: KernelK, flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId)
    requires
        own_shard_empty_while_halting(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        offline_requests_clear_while_halting(pre.cpu_op.view(), pre.cpu_offline_mp),
        index_valid(NUM_CPUS, cpu_id),
        post.cpu_op == pre.cpu_op,
        post.cpu_arr == pre.cpu_arr,
        post.sched_mp == pre.sched_mp,
        post.cpu_offline_mp.unchanged_except(&pre.cpu_offline_mp, flags_ptr),
        post.cpu_offline_mp.spec_index(flags_ptr).flags.entries_unchanged_except(&pre.cpu_offline_mp.spec_index(flags_ptr).flags, cpu_id),
        !cpu_halting_with_no_vector_pending(pre.cpu_op.view(), cpu_id) || !post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested,
    ensures
        own_shard_empty_while_halting(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        offline_requests_clear_while_halting(post.cpu_op.view(), post.cpu_offline_mp),
{
    cpu_op_unchanged_implies_halting_cpus_were_halting_in_same_op(pre.cpu_op.view(), post.cpu_op.view());
    offline_table_changed_in_one_cell_implies_no_other_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, flags_ptr, cpu_id);
    assert forall|c: CpuId| #![trigger post.cpu_op.view().interrupts()[c as int]]
        index_valid(NUM_CPUS, c) && cpu_halting_with_no_vector_pending(post.cpu_op.view(), c) implies {
            &&& post.cpu_arr.spec_index(c).view().view().view().owning_ctn == pre.cpu_arr.spec_index(c).view().view().view().owning_ctn
            &&& nonempty_shards_were_nonempty_under_same_owner(pre.sched_mp, post.sched_mp, c)
            &&& no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, c)
        } by {
        if c == cpu_id {
            assert forall|f: RwLockCpuOfflineFlagsPtr| #![trigger post.cpu_offline_mp.spec_index(f).flags.spec_index(c)]
                post.cpu_offline_mp.dom().contains(f) && post.cpu_offline_mp.spec_index(f).flags.spec_index(c).view().view().requested
                implies pre.cpu_offline_mp.dom().contains(f) && pre.cpu_offline_mp.spec_index(f).flags.spec_index(c).view().view().requested by {
                assert(pre.cpu_offline_mp.dom().contains(f));
                assert(f != flags_ptr);
            }
        } else {
            assert(no_offline_request_newly_set(pre.cpu_offline_mp, post.cpu_offline_mp, c));
        }
    }
    no_new_work_for_halting_cpus_implies_halting_invariants_preserved(pre, post);
}

/// `post` is `pre`, or `pre` with the wake-up vector raised on cpu `target` (`ipi_wake_for_work`).
pub open spec fn cpu_op_unchanged_or_wake_raised(pre: CpuOpArray, post: CpuOpArray, target: CpuId) -> bool {
    &&& post.view() == pre.view()
    &&& post.store_buffers() == pre.store_buffers()
    &&& post.halt_decided() == pre.halt_decided()
    &&& (post.interrupts() == pre.interrupts() || post.interrupts() == pre.interrupts().update(target as int, CpuInterruptState {
        pending: pre.interrupts()[target as int].pending.insert(InterruptVector::Wake), ..pre.interrupts()[target as int]
    }))
}

/// A wake-up vector raised on `target`, if any, keeps the conjuncts of `inv()` that read only the cpu operation states,
/// and no cpu is newly halting with no vector pending.
pub proof fn cpu_op_unchanged_or_wake_raised_implies_cpu_op_conjuncts(pre: KernelK, post: KernelK, target: CpuId)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, target),
        cpu_op_unchanged_or_wake_raised(pre.cpu_op.view(), post.cpu_op.view(), target),
    ensures
        store_buffers_empty_in_step_or_off(post.cpu_op.view()),
        cpu_interrupt_state_wf(post.cpu_op.view()),
        pending_stores_covered_by_tlb(post.cpu_op.view(), pre.cpu_hw_cr3_pcid, pre.cpu_tlb),
        halting_cpus_were_halting_in_same_op(pre.cpu_op.view(), post.cpu_op.view()),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), target);
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert forall|c: CpuId| #![trigger post.cpu_op.view().interrupts()[c as int]] index_valid(NUM_CPUS, c) implies {
        &&& post.cpu_op.view().interrupts()[c as int].interrupt_flag == pre.cpu_op.view().interrupts()[c as int].interrupt_flag
        &&& post.cpu_op.view().interrupts()[c as int].halted == pre.cpu_op.view().interrupts()[c as int].halted
        &&& post.cpu_op.view().halt_decided()[c as int] == pre.cpu_op.view().halt_decided()[c as int]
    } by {}
    assert(cpu_interrupt_state_wf(post.cpu_op.view())) by { reveal(cpu_interrupt_state_wf); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), pre.cpu_hw_cr3_pcid, pre.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
}
}
