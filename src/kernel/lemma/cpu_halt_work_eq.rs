use vstd::prelude::*;
use crate::*;
use crate::kernel::*;

verus! {
/// Every cpu that may halt unwoken in `post` did so in `pre`, in the same running state.
pub open spec fn cpus_that_may_halt_did(pre: CpuOpArray, post: CpuOpArray) -> bool {
    forall|cpu_id: CpuId| #![trigger post.irq()[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) && cpu_may_halt_unwoken(post, cpu_id)
            ==> cpu_may_halt_unwoken(pre, cpu_id) && post.view()[cpu_id as int] == pre.view()[cpu_id as int]
}

/// Shard `cpu_id` of a scheduler in `post` is nonempty only if it was nonempty in `pre`, in a scheduler of the same
/// container.
pub open spec fn shard_nonempty_only_if_was(pre: SchedulerUnLockedMap, post: SchedulerUnLockedMap, cpu_id: CpuId) -> bool {
    forall|sched_ptr: RwLockSchedulerPtr| #![trigger post.spec_index(sched_ptr).shards.spec_index(cpu_id)]
        post.dom().contains(sched_ptr) && post.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0 ==> {
            &&& pre.dom().contains(sched_ptr)
            &&& pre.spec_index(sched_ptr).owning_ctn == post.spec_index(sched_ptr).owning_ctn
            &&& pre.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0
        }
}

/// The request bit of `cpu_id` is set in a table of `post` only if it was set there in `pre`.
pub open spec fn offline_request_set_only_if_was(pre: CpuOfflineFlagsUnLockedMap, post: CpuOfflineFlagsUnLockedMap, cpu_id: CpuId) -> bool {
    forall|flags_ptr: RwLockCpuOfflineFlagsPtr| #![trigger post.spec_index(flags_ptr).flags.spec_index(cpu_id)]
        post.dom().contains(flags_ptr) && post.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested
            ==> pre.dom().contains(flags_ptr) && pre.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested
}

/// The two halt-work conjuncts of `inv()` carry over to `post` when every cpu that may halt unwoken in `post` did so in
/// `pre`, in the same running state, with the same owning container, no shard of it newly nonempty and no request bit of
/// it newly set.
pub proof fn cpu_halt_work_wf_preserved(pre: KernelK, post: KernelK)
    requires
        idle_cpus_that_may_halt_have_empty_shards(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        cpus_that_may_halt_have_no_offline_request(pre.cpu_op.view(), pre.cpu_offline_mp),
        cpus_that_may_halt_did(pre.cpu_op.view(), post.cpu_op.view()),
        forall|cpu_id: CpuId| #![trigger post.cpu_op.view().irq()[cpu_id as int]]
            index_valid(NUM_CPUS, cpu_id) && cpu_may_halt_unwoken(post.cpu_op.view(), cpu_id) ==> {
                &&& post.cpu_op.view().view()[cpu_id as int] is Idle ==> {
                    &&& post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
                    &&& shard_nonempty_only_if_was(pre.sched_mp, post.sched_mp, cpu_id)
                }
                &&& offline_request_set_only_if_was(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id)
            },
    ensures
        idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp),
{
    reveal(idle_cpus_that_may_halt_have_empty_shards);
    reveal(cpus_that_may_halt_have_no_offline_request);
    assert forall|sched_ptr: RwLockSchedulerPtr, cpu_id: CpuId|
        post.sched_mp.dom().contains(sched_ptr) && index_valid(NUM_CPUS, cpu_id)
            && post.sched_mp.spec_index(sched_ptr).owning_ctn == post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            && post.cpu_op.view().view()[cpu_id as int] is Idle && cpu_may_halt_unwoken(post.cpu_op.view(), cpu_id)
        implies post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() == 0 by {
        assert(cpu_may_halt_unwoken(pre.cpu_op.view(), cpu_id) && post.cpu_op.view().view()[cpu_id as int] == pre.cpu_op.view().view()[cpu_id as int]);
        if post.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0 {
            assert(pre.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0);
        }
    }
    assert forall|flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId|
        post.cpu_offline_mp.dom().contains(flags_ptr) && index_valid(NUM_CPUS, cpu_id) && cpu_may_halt_unwoken(post.cpu_op.view(), cpu_id)
        implies !post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested by {
        assert(cpu_may_halt_unwoken(pre.cpu_op.view(), cpu_id));
        if post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested {
            assert(pre.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested);
        }
    }
}

/// The halt-work conjuncts carry over when the cpus that may halt unwoken, their owners, the schedulers and the offline
/// request tables are as before (the interrupt state of a cpu inside a kernel step, or of a cpu that just received a vector,
/// may differ).
pub proof fn cpu_halt_work_wf_preserved_frame(pre: KernelK, post: KernelK)
    requires
        idle_cpus_that_may_halt_have_empty_shards(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        cpus_that_may_halt_have_no_offline_request(pre.cpu_op.view(), pre.cpu_offline_mp),
        cpus_that_may_halt_did(pre.cpu_op.view(), post.cpu_op.view()),
        forall|cpu_id: CpuId| #![trigger post.cpu_arr.spec_index(cpu_id)]
            index_valid(NUM_CPUS, cpu_id) ==> post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        scheduler_invariant_fields_unchanged(pre.sched_mp, post.sched_mp),
        cpu_offline_flags_invariant_fields_unchanged(pre.cpu_offline_mp, post.cpu_offline_mp),
    ensures
        idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp),
{
    assert forall|cpu_id: CpuId| #![trigger post.cpu_op.view().irq()[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) && cpu_may_halt_unwoken(post.cpu_op.view(), cpu_id) implies {
            &&& post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            &&& shard_nonempty_only_if_was(pre.sched_mp, post.sched_mp, cpu_id)
            &&& offline_request_set_only_if_was(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id)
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
    cpu_halt_work_wf_preserved(pre, post);
}

/// A cpu whose running state and interrupt state are unchanged may halt unwoken exactly as before; so does every cpu when
/// only cpus inside a kernel step in `post`, or cpus that gained a pending vector, changed.
pub proof fn cpus_that_may_halt_did_when_unchanged(pre: CpuOpArray, post: CpuOpArray)
    requires
        post.view() == pre.view(),
        post.irq() == pre.irq(),
    ensures cpus_that_may_halt_did(pre, post),
{}

/// The halt-work conjuncts after the own cpu `cpu_id` leaves its kernel step (`wunlock_own_cpu_eof`). With its flag set it
/// cannot halt before its next step. With its flag clear it may halt unwoken: as an Off cpu it has no request bit
/// (`cpu_offline_flags_wf`) and its run queues do not count; as an Idle cpu it has no work of its own, which the caller
/// checked (`cpu_has_no_own_work`).
pub proof fn cpu_halt_work_wf_after_step_exit(pre: KernelK, post: KernelK, cpu_id: CpuId, interrupts_on: bool)
    requires
        idle_cpus_that_may_halt_have_empty_shards(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        cpus_that_may_halt_have_no_offline_request(pre.cpu_op.view(), pre.cpu_offline_mp),
        cpu_interrupt_state_wf(pre.cpu_op.view()),
        cpu_offline_flags_wf(pre.cpu_offline_mp, pre.cpu_arr),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        pre.cpu_op.view().view().len() == NUM_CPUS,
        !interrupts_on ==> !(pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running),
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(pre.cpu_arr.spec_index(cpu_id).view().view().view().state)),
        post.cpu_op.view().irq() == if interrupts_on {
            pre.cpu_op.view().irq().update(cpu_id as int, CpuIrqState { interrupts_on: true, ..pre.cpu_op.view().irq()[cpu_id as int] })
        } else { pre.cpu_op.view().irq() },
        forall|any_cpu_id: CpuId| #![trigger post.cpu_arr.spec_index(any_cpu_id)]
            index_valid(NUM_CPUS, any_cpu_id) ==> post.cpu_arr.spec_index(any_cpu_id).view().view().view() == pre.cpu_arr.spec_index(any_cpu_id).view().view().view(),
        post.sched_mp == pre.sched_mp,
        post.cpu_offline_mp == pre.cpu_offline_mp,
        !interrupts_on && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Idle ==> cpu_has_no_own_work(pre.cpu_arr, pre.sched_mp, pre.cpu_offline_mp, cpu_id),
    ensures
        idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), cpu_id);
    reveal(idle_cpus_that_may_halt_have_empty_shards);
    reveal(cpus_that_may_halt_have_no_offline_request);
    reveal(cpu_offline_flags_wf);
    let state = pre.cpu_arr.spec_index(cpu_id).view().view().view().state;
    assert forall|sched_ptr: RwLockSchedulerPtr, c: CpuId|
        post.sched_mp.dom().contains(sched_ptr) && index_valid(NUM_CPUS, c)
            && post.sched_mp.spec_index(sched_ptr).owning_ctn == post.cpu_arr.spec_index(c).view().view().view().owning_ctn
            && post.cpu_op.view().view()[c as int] is Idle && cpu_may_halt_unwoken(post.cpu_op.view(), c)
        implies post.sched_mp.spec_index(sched_ptr).shard(c).queue.view().len() == 0 by {
        if c != cpu_id {
            assert(cpu_may_halt_unwoken(pre.cpu_op.view(), c));
            assert(pre.cpu_op.view().irq()[c as int] == post.cpu_op.view().irq()[c as int]);
        } else {
            assert(!interrupts_on);
            assert(state is Idle);
        }
    }
    assert forall|flags_ptr: RwLockCpuOfflineFlagsPtr, c: CpuId|
        post.cpu_offline_mp.dom().contains(flags_ptr) && index_valid(NUM_CPUS, c) && cpu_may_halt_unwoken(post.cpu_op.view(), c)
        implies !post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(c).view().view().requested by {
        if c != cpu_id {
            assert(cpu_may_halt_unwoken(pre.cpu_op.view(), c));
            assert(pre.cpu_op.view().irq()[c as int] == post.cpu_op.view().irq()[c as int]);
        } else {
            assert(!interrupts_on);
            assert(state is Idle || state is Off);
        }
    }
}

/// Cpu `cpu_id` of container `ctn_ptr` has no work of its own when its shard in the container's scheduler is empty and its
/// bit in the container's offline request table is clear: no other scheduler belongs to the container
/// (`container_scheduler_wf`), and a set bit lies only in the table of the cpu's container (`cpu_offline_flags_wf`).
pub proof fn cpu_has_no_own_work_from_own_cells(k: KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr)
    requires
        k.inv(),
        index_valid(NUM_CPUS, cpu_id),
        k.ctn_mp.dom().contains(ctn_ptr),
        k.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
        scheduler_shards_of(k.sched_mp.spec_index(k.ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr))[cpu_id as int].len() == 0,
        !cpu_offline_requests_of(k.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(ctn_ptr)))[cpu_id as int],
    ensures
        cpu_has_no_own_work(k.cpu_arr, k.sched_mp, k.cpu_offline_mp, cpu_id),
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

/// The halt-work conjuncts carry over a section that changes shards `shard_a` and `shard_b` of scheduler `sched_ptr` and
/// nothing else they read, apart from cpu entries that keep their owning container: each changed shard does not grow, or
/// its cpu cannot halt unwoken (it is inside a kernel step, or a vector is pending for it).
pub proof fn cpu_halt_work_wf_preserved_changed_shards(pre: KernelK, post: KernelK, sched_ptr: RwLockSchedulerPtr, shard_a: CpuId, shard_b: CpuId)
    requires
        idle_cpus_that_may_halt_have_empty_shards(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        cpus_that_may_halt_have_no_offline_request(pre.cpu_op.view(), pre.cpu_offline_mp),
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
        !cpu_may_halt_unwoken(pre.cpu_op.view(), shard_a)
            || post.sched_mp.spec_index(sched_ptr).shard(shard_a).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_a).queue.view().len(),
        !cpu_may_halt_unwoken(pre.cpu_op.view(), shard_b)
            || post.sched_mp.spec_index(sched_ptr).shard(shard_b).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_b).queue.view().len(),
    ensures
        idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp),
{
    cpus_that_may_halt_did_when_unchanged(pre.cpu_op.view(), post.cpu_op.view());
    cpu_halt_work_wf_preserved_changed_shards_woke(pre, post, sched_ptr, shard_a, shard_b);
}

/// `cpu_halt_work_wf_preserved_changed_shards` when the section may also have raised vectors: every cpu that may halt unwoken
/// afterwards did so before, and each changed shard's cpu cannot halt unwoken afterwards or the shard did not grow.
pub proof fn cpu_halt_work_wf_preserved_changed_shards_woke(pre: KernelK, post: KernelK, sched_ptr: RwLockSchedulerPtr, shard_a: CpuId, shard_b: CpuId)
    requires
        idle_cpus_that_may_halt_have_empty_shards(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        cpus_that_may_halt_have_no_offline_request(pre.cpu_op.view(), pre.cpu_offline_mp),
        index_valid(NUM_CPUS, shard_a),
        index_valid(NUM_CPUS, shard_b),
        cpus_that_may_halt_did(pre.cpu_op.view(), post.cpu_op.view()),
        post.cpu_offline_mp == pre.cpu_offline_mp,
        forall|c: CpuId| #![trigger post.cpu_arr.spec_index(c)]
            index_valid(NUM_CPUS, c) && post.cpu_op.view().view()[c as int] is Idle && cpu_may_halt_unwoken(post.cpu_op.view(), c)
                ==> post.cpu_arr.spec_index(c).view().view().view().owning_ctn == pre.cpu_arr.spec_index(c).view().view().view().owning_ctn,
        post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr),
        post.sched_mp.spec_index(sched_ptr).owning_ctn == pre.sched_mp.spec_index(sched_ptr).owning_ctn,
        forall|c: CpuId| #![trigger post.sched_mp.spec_index(sched_ptr).shards.spec_index(c)]
            index_valid(NUM_CPUS, c) && c != shard_a && c != shard_b ==> post.sched_mp.spec_index(sched_ptr).shards.spec_index(c) == pre.sched_mp.spec_index(sched_ptr).shards.spec_index(c),
        !cpu_may_halt_unwoken(post.cpu_op.view(), shard_a)
            || post.sched_mp.spec_index(sched_ptr).shard(shard_a).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_a).queue.view().len(),
        !cpu_may_halt_unwoken(post.cpu_op.view(), shard_b)
            || post.sched_mp.spec_index(sched_ptr).shard(shard_b).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_b).queue.view().len(),
    ensures
        idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp),
{
    assert forall|cpu_id: CpuId| #![trigger post.cpu_op.view().irq()[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) && cpu_may_halt_unwoken(post.cpu_op.view(), cpu_id) implies {
            &&& post.cpu_op.view().view()[cpu_id as int] is Idle ==> {
                &&& post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
                &&& shard_nonempty_only_if_was(pre.sched_mp, post.sched_mp, cpu_id)
            }
            &&& offline_request_set_only_if_was(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id)
        } by {
        if post.cpu_op.view().view()[cpu_id as int] is Idle {
            assert(post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn);
        }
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
    cpu_halt_work_wf_preserved(pre, post);
}

/// `cpu_halt_work_wf_preserved_changed_shards` for one changed shard.
pub proof fn cpu_halt_work_wf_preserved_changed_shard(pre: KernelK, post: KernelK, sched_ptr: RwLockSchedulerPtr, shard_cpu: CpuId)
    requires
        idle_cpus_that_may_halt_have_empty_shards(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        cpus_that_may_halt_have_no_offline_request(pre.cpu_op.view(), pre.cpu_offline_mp),
        index_valid(NUM_CPUS, shard_cpu),
        post.cpu_op == pre.cpu_op,
        post.cpu_offline_mp == pre.cpu_offline_mp,
        forall|c: CpuId| #![trigger post.cpu_arr.spec_index(c)]
            index_valid(NUM_CPUS, c) ==> post.cpu_arr.spec_index(c).view().view().view().owning_ctn == pre.cpu_arr.spec_index(c).view().view().view().owning_ctn,
        post.sched_mp.unchanged_except(&pre.sched_mp, sched_ptr),
        post.sched_mp.spec_index(sched_ptr).owning_ctn == pre.sched_mp.spec_index(sched_ptr).owning_ctn,
        post.sched_mp.spec_index(sched_ptr).shards.entries_unchanged_except(&pre.sched_mp.spec_index(sched_ptr).shards, shard_cpu),
        !cpu_may_halt_unwoken(pre.cpu_op.view(), shard_cpu)
            || post.sched_mp.spec_index(sched_ptr).shard(shard_cpu).queue.view().len() <= pre.sched_mp.spec_index(sched_ptr).shard(shard_cpu).queue.view().len(),
    ensures
        idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp),
{
    cpu_halt_work_wf_preserved_changed_shards(pre, post, sched_ptr, shard_cpu, shard_cpu);
}

/// The halt-work conjuncts carry over a section of the own cpu `local`, which cannot halt unwoken after it (it is inside
/// its kernel step): whatever the section did to `local`'s entry, run queues and request bits, every other cpu keeps its
/// owning container, gains no run queue and no request bit, and may halt unwoken only if it did so before.
pub proof fn cpu_halt_work_wf_preserved_local(pre: KernelK, post: KernelK, local: CpuId)
    requires
        idle_cpus_that_may_halt_have_empty_shards(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        cpus_that_may_halt_have_no_offline_request(pre.cpu_op.view(), pre.cpu_offline_mp),
        index_valid(NUM_CPUS, local),
        cpus_that_may_halt_did(pre.cpu_op.view(), post.cpu_op.view()),
        !cpu_may_halt_unwoken(post.cpu_op.view(), local),
        forall|c: CpuId| #![trigger post.cpu_arr.spec_index(c)]
            index_valid(NUM_CPUS, c) && c != local ==> post.cpu_arr.spec_index(c).view().view().view().owning_ctn == pre.cpu_arr.spec_index(c).view().view().view().owning_ctn,
        forall|c: CpuId| #![trigger shard_nonempty_only_if_was(pre.sched_mp, post.sched_mp, c)]
            index_valid(NUM_CPUS, c) && c != local ==> shard_nonempty_only_if_was(pre.sched_mp, post.sched_mp, c),
        forall|c: CpuId| #![trigger offline_request_set_only_if_was(pre.cpu_offline_mp, post.cpu_offline_mp, c)]
            index_valid(NUM_CPUS, c) && c != local ==> offline_request_set_only_if_was(pre.cpu_offline_mp, post.cpu_offline_mp, c),
    ensures
        idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp),
{
    assert forall|cpu_id: CpuId| #![trigger post.cpu_op.view().irq()[cpu_id as int]]
        index_valid(NUM_CPUS, cpu_id) && cpu_may_halt_unwoken(post.cpu_op.view(), cpu_id) implies {
            &&& post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
            &&& shard_nonempty_only_if_was(pre.sched_mp, post.sched_mp, cpu_id)
            &&& offline_request_set_only_if_was(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id)
        } by {
        assert(cpu_id != local);
        assert(post.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn);
        assert(shard_nonempty_only_if_was(pre.sched_mp, post.sched_mp, cpu_id));
        assert(offline_request_set_only_if_was(pre.cpu_offline_mp, post.cpu_offline_mp, cpu_id));
    }
    cpu_halt_work_wf_preserved(pre, post);
}

/// A scheduler map changed only in shard `changed_cpu` of scheduler `sched_ptr`, which keeps its container, gains no run
/// queue on any other shard.
pub proof fn shards_nonempty_only_if_was_except_one(pre: SchedulerUnLockedMap, post: SchedulerUnLockedMap, sched_ptr: RwLockSchedulerPtr, changed_cpu: CpuId)
    requires
        post.unchanged_except(&pre, sched_ptr),
        post.spec_index(sched_ptr).owning_ctn == pre.spec_index(sched_ptr).owning_ctn,
        post.spec_index(sched_ptr).shards.entries_unchanged_except(&pre.spec_index(sched_ptr).shards, changed_cpu),
    ensures
        forall|c: CpuId| #![trigger shard_nonempty_only_if_was(pre, post, c)]
            index_valid(NUM_CPUS, c) && c != changed_cpu ==> shard_nonempty_only_if_was(pre, post, c),
{
    assert forall|c: CpuId| #![trigger shard_nonempty_only_if_was(pre, post, c)]
        index_valid(NUM_CPUS, c) && c != changed_cpu implies shard_nonempty_only_if_was(pre, post, c) by {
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
pub proof fn offline_requests_set_only_if_was_except_one(pre: CpuOfflineFlagsUnLockedMap, post: CpuOfflineFlagsUnLockedMap, flags_ptr: RwLockCpuOfflineFlagsPtr, changed_cpu: CpuId)
    requires
        post.unchanged_except(&pre, flags_ptr),
        post.spec_index(flags_ptr).flags.entries_unchanged_except(&pre.spec_index(flags_ptr).flags, changed_cpu),
    ensures
        forall|c: CpuId| #![trigger offline_request_set_only_if_was(pre, post, c)]
            index_valid(NUM_CPUS, c) && c != changed_cpu ==> offline_request_set_only_if_was(pre, post, c),
{
    assert forall|c: CpuId| #![trigger offline_request_set_only_if_was(pre, post, c)]
        index_valid(NUM_CPUS, c) && c != changed_cpu implies offline_request_set_only_if_was(pre, post, c) by {
        assert forall|f: RwLockCpuOfflineFlagsPtr| #![trigger post.spec_index(f).flags.spec_index(c)]
            post.dom().contains(f) && post.spec_index(f).flags.spec_index(c).view().view().requested
            implies pre.dom().contains(f) && pre.spec_index(f).flags.spec_index(c).view().view().requested by {
            assert(pre.dom().contains(f));
            if f == flags_ptr { assert(post.spec_index(f).flags.spec_index(c) == pre.spec_index(f).flags.spec_index(c)); }
        }
    }
}

/// The halt-work conjuncts carry over a section that changes only cell `cpu_id` of offline request table `flags_ptr`
/// among what they read: the bit is clear afterwards, or the cpu cannot halt unwoken.
pub proof fn cpu_halt_work_wf_preserved_request_cell(pre: KernelK, post: KernelK, flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId)
    requires
        idle_cpus_that_may_halt_have_empty_shards(pre.cpu_op.view(), pre.cpu_arr, pre.sched_mp),
        cpus_that_may_halt_have_no_offline_request(pre.cpu_op.view(), pre.cpu_offline_mp),
        index_valid(NUM_CPUS, cpu_id),
        post.cpu_op == pre.cpu_op,
        post.cpu_arr == pre.cpu_arr,
        post.sched_mp == pre.sched_mp,
        post.cpu_offline_mp.unchanged_except(&pre.cpu_offline_mp, flags_ptr),
        post.cpu_offline_mp.spec_index(flags_ptr).flags.entries_unchanged_except(&pre.cpu_offline_mp.spec_index(flags_ptr).flags, cpu_id),
        !cpu_may_halt_unwoken(pre.cpu_op.view(), cpu_id) || !post.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().view().requested,
    ensures
        idle_cpus_that_may_halt_have_empty_shards(post.cpu_op.view(), post.cpu_arr, post.sched_mp),
        cpus_that_may_halt_have_no_offline_request(post.cpu_op.view(), post.cpu_offline_mp),
{
    cpus_that_may_halt_did_when_unchanged(pre.cpu_op.view(), post.cpu_op.view());
    offline_requests_set_only_if_was_except_one(pre.cpu_offline_mp, post.cpu_offline_mp, flags_ptr, cpu_id);
    assert forall|c: CpuId| #![trigger post.cpu_op.view().irq()[c as int]]
        index_valid(NUM_CPUS, c) && cpu_may_halt_unwoken(post.cpu_op.view(), c) implies {
            &&& post.cpu_arr.spec_index(c).view().view().view().owning_ctn == pre.cpu_arr.spec_index(c).view().view().view().owning_ctn
            &&& shard_nonempty_only_if_was(pre.sched_mp, post.sched_mp, c)
            &&& offline_request_set_only_if_was(pre.cpu_offline_mp, post.cpu_offline_mp, c)
        } by {
        if c == cpu_id {
            assert forall|f: RwLockCpuOfflineFlagsPtr| #![trigger post.cpu_offline_mp.spec_index(f).flags.spec_index(c)]
                post.cpu_offline_mp.dom().contains(f) && post.cpu_offline_mp.spec_index(f).flags.spec_index(c).view().view().requested
                implies pre.cpu_offline_mp.dom().contains(f) && pre.cpu_offline_mp.spec_index(f).flags.spec_index(c).view().view().requested by {
                assert(pre.cpu_offline_mp.dom().contains(f));
                assert(f != flags_ptr);
            }
        } else {
            assert(offline_request_set_only_if_was(pre.cpu_offline_mp, post.cpu_offline_mp, c));
        }
    }
    cpu_halt_work_wf_preserved(pre, post);
}

/// `post` is `pre`, or `pre` with the wake-up vector raised on cpu `target` (`ipi_raise_wake`).
pub open spec fn cpu_op_same_or_woke(pre: CpuOpArray, post: CpuOpArray, target: CpuId) -> bool {
    &&& post.view() == pre.view()
    &&& post.store_buffers() == pre.store_buffers()
    &&& (post.irq() == pre.irq() || post.irq() == pre.irq().update(target as int, CpuIrqState {
        pending: pre.irq()[target as int].pending.insert(IrqVector::Wake), ..pre.irq()[target as int]
    }))
}

/// A wake-up vector raised on `target`, if any, keeps the conjuncts of `inv()` that read only the cpu operation states,
/// and no cpu newly may halt unwoken.
pub proof fn cpu_op_same_or_woke_keeps_cpu_op_conjuncts(pre: KernelK, post: KernelK, target: CpuId)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, target),
        cpu_op_same_or_woke(pre.cpu_op.view(), post.cpu_op.view(), target),
    ensures
        store_buffers_empty_in_step_or_off(post.cpu_op.view()),
        cpu_interrupt_state_wf(post.cpu_op.view()),
        pending_stores_covered_by_tlb(post.cpu_op.view(), pre.cpu_hw_cr3_pcid, pre.cpu_tlb),
        cpus_that_may_halt_did(pre.cpu_op.view(), post.cpu_op.view()),
{
    cpu_interrupt_state_wf_at(pre.cpu_op.view(), target);
    assert(store_buffers_empty_in_step_or_off(post.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(cpu_interrupt_state_wf(post.cpu_op.view())) by { reveal(cpu_interrupt_state_wf); };
    assert(pending_stores_covered_by_tlb(post.cpu_op.view(), pre.cpu_hw_cr3_pcid, pre.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
}
}
