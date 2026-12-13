use vstd::prelude::*;
use crate::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn kill_process_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let target = kill_process_target(old_u, cpu_id);
    let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
    let thrd_ptr = kill_process_least_usize(changed);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[thrd_ptr].endpoint_descriptors[j] != old_u.thread_map[thrd_ptr].endpoint_descriptors[j]);
    let woken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is WAITING_REPLY && new_u.thread_map[t].state is SCHEDULED);
    let taken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is DANGLING && new_u.thread_map[t].state is KILLED);
    let in_b = new_u.container_map.dom().filter(|c: RwLockContainerPtr| in_domain(new_u, b, c));
    let quotas = Map::new(in_b, |c: RwLockContainerPtr| (new_u.container_map[c].quota_4k, new_u.container_map[c].quota_2m, new_u.container_map[c].quota_1g));
    match label {
        StepLabel::KillProcessDescriptorDropped | StepLabel::KillProcessEndpointReleased =>
            StepChoice::Reclaim(thrd_ptr, kill_process_least_from(dropped.to_iset(), 0, MAX_NUM_ENDPOINT_DESCRIPTORS as int)),
        StepLabel::KillProcessCallerWoken => StepChoice::Reclaim(old_u.thread_map[kill_process_least_usize(woken)].callee->Some_0, 0),
        StepLabel::KillProcessCallerTakenOver => StepChoice::Reclaim(old_u.thread_map[kill_process_least_usize(taken)].callee->Some_0, 0),
        StepLabel::KillProcessDanglingReclaimed => StepChoice::Reclaim(kill_process_least_usize(old_u.thread_map.dom().difference(new_u.thread_map.dom())), 0),
        StepLabel::KillProcessTableHidden => StepChoice::Held(new_u.process_map[target].pagetable != old_u.process_map[target].pagetable),
        StepLabel::KillProcessRefund | StepLabel::KillProcessRetire => StepChoice::Quotas(quotas, None),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn kill_process_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// The least member of `s` from `from` below `bound`; a value at or above `bound` when there is none.
pub open spec fn kill_process_least_from(s: ISet<int>, from: int, bound: int) -> int
    decreases bound - from,
{
    if from >= bound || s.contains(from) { from } else { kill_process_least_from(s, from + 1, bound) }
}

/// The least element of `s`.
pub open spec fn kill_process_least_usize(s: Set<usize>) -> usize {
    kill_process_least_from(ISet::new(|i: int| 0 <= i <= usize::MAX && s.contains(i as usize)), 0, usize::MAX + 1) as usize
}

/// The 4K, 2M and 1G mappings and window locks of `t` under the L4 index `i`.
pub open spec fn kill_process_l4_keys(t: PageTableU, i: int) -> ISet<VAddr> {
    ISet::new(|va: VAddr| pagetable_has_key(t, va) && spec_v2l4index(va) as int == i)
}

/// The lowest L4 index that keys an entry of `t`.
pub open spec fn kill_process_lowest_l4_index(t: PageTableU) -> int {
    kill_process_least_from(ISet::new(|i: int| kill_process_l4_keys(t, i) != ISet::<VAddr>::empty()), 0, usize::MAX + 1)
}

/// `t` without its mappings and window locks under its lowest L4 index (`process_pagetable_lowest_l4_hidden`).
pub open spec fn kill_process_lowest_l4_hidden(t: PageTableU) -> PageTableU {
    let l = kill_process_lowest_l4_index(t);
    PageTableU {
        mapping_4k: t.mapping_4k.restrict(t.mapping_4k.dom().filter(|va: VAddr| spec_v2l4index(va) as int != l)),
        mapping_2m: t.mapping_2m.restrict(t.mapping_2m.dom().filter(|va: VAddr| spec_v2l4index(va) as int != l)),
        mapping_1g: t.mapping_1g.restrict(t.mapping_1g.dom().filter(|va: VAddr| spec_v2l4index(va) as int != l)),
        pagetable_window_locks: t.pagetable_window_locks.restrict(t.pagetable_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) as int != l)),
        ..t
    }
}

/// The marked process and stage that the killer's progress `progress` records (`kill_process_target_and_stage`).
pub open spec fn kill_process_record_of(progress: SyscallProgress) -> (RwLockProcessPtr, KillStage) {
    match progress {
        SyscallProgress::KillProcess { process, stage } => (process, stage),
        SyscallProgress::KillContainer { stage: ContainerKillStage::Process { process, stage }, .. } => (process, stage),
        _ => arbitrary(),
    }
}

/// The killer `killer` moved to `process` at `stage` (`kill_process_killer_at`).
pub open spec fn kill_process_killer_moved(killer: ThreadU, process: RwLockProcessPtr, stage: KillStage) -> ThreadU {
    ThreadU {
        syscall_progress: match killer.syscall_progress->Some_0 {
            SyscallProgress::KillContainer { container, .. } => Some(SyscallProgress::KillContainer { container, stage: ContainerKillStage::Process { process, stage } }),
            _ => kill_process_progress(process, stage),
        },
        ..killer
    }
}

/// A member `x` of `s` from `from` below `bound` makes the least member of `s` from `from` a member of `s`, at most `x`.
pub proof fn kill_process_member_implies_least_from_member(s: ISet<int>, from: int, bound: int, x: int)
    requires s.contains(x), from <= x < bound,
    ensures s.contains(kill_process_least_from(s, from, bound)), from <= kill_process_least_from(s, from, bound) <= x,
    decreases x - from,
{ if !s.contains(from) { kill_process_member_implies_least_from_member(s, from + 1, bound, x); } }

/// A nonempty `s` of integers in `[0, bound)` holds its least member.
pub proof fn kill_process_nonempty_implies_least_from_member(s: Set<int>, bound: int)
    requires s.len() != 0, forall|x: int| #![trigger s.contains(x)] s.contains(x) ==> 0 <= x < bound,
    ensures s.contains(kill_process_least_from(s.to_iset(), 0, bound)),
{
    assert forall|x: int| #![trigger s.contains(x)] s.contains(x) implies s.contains(kill_process_least_from(s.to_iset(), 0, bound)) by {
        kill_process_member_implies_least_from_member(s.to_iset(), 0, bound, x);
    };
    if !s.contains(kill_process_least_from(s.to_iset(), 0, bound)) { assert(s =~= Set::<int>::empty()); }
}

/// A member `x` of `s` makes the least element of `s` a member of `s`, at most `x`.
pub proof fn kill_process_member_implies_least_usize_member(s: Set<usize>, x: usize)
    requires s.contains(x),
    ensures s.contains(kill_process_least_usize(s)), kill_process_least_usize(s) <= x,
{ kill_process_member_implies_least_from_member(ISet::new(|i: int| 0 <= i <= usize::MAX && s.contains(i as usize)), 0, usize::MAX + 1, x as int); }

/// A nonempty `s` holds its least element.
pub proof fn kill_process_nonempty_implies_least_usize_member(s: Set<usize>)
    requires s.len() != 0,
    ensures s.contains(kill_process_least_usize(s)),
{
    assert forall|x: usize| #![trigger s.contains(x)] s.contains(x) implies s.contains(kill_process_least_usize(s)) by { kill_process_member_implies_least_usize_member(s, x); };
    if !s.contains(kill_process_least_usize(s)) { assert(s =~= Set::<usize>::empty()); }
}

/// Equal views of `b` give the second state the container `b` and the same stepping cpu of `b`.
pub proof fn kill_process_equal_views_implies_steps_in_domain(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
    ensures u2.container_map.dom().contains(b), steps_in_domain(u2, cpu_id, b), u2.cpu_array[cpu_id as int] == u1.cpu_array[cpu_id as int],
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b));
}

/// The killer and the target of a process kill on a cpu of `b` lie in `b`.
pub proof fn kill_process_step_pre_implies_killer_and_target_in_domain(u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b), kill_process_middle_step_pre(u, cpu_id),
    ensures
        u.thread_map.dom().contains(kill_killer(u, cpu_id)), in_domain(u, b, u.thread_map[kill_killer(u, cpu_id)].owning_container),
        u.process_map.dom().contains(kill_process_target(u, cpu_id)), in_domain(u, b, u.process_map[kill_process_target(u, cpu_id)].owning_container),
        u.container_map.dom().contains(u.process_map[kill_process_target(u, cpu_id)].owning_container),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_ownership_wf);
    let owner = u.cpu_array[cpu_id as int].owning_container;
    let container = u.process_map[kill_process_target(u, cpu_id)].owning_container;
    assert(in_domain(u, b, container)) by {
        reveal(kernel_u_container_tree_wf);
        if container != owner {
            if owner != b { assert(u.container_map[owner].uppertree_seq.contains(b)); }
            assert(u.container_map[container].uppertree_seq.contains(b));
        }
    };
}

/// A killed-thread descriptor release takes the least thread it changes and the least descriptor of it that it drops.
pub proof fn kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(u: KernelU, n: KernelU, cpu_id: CpuId)
    requires kernel_u_killed_thread_descriptor_dropped(u, n, cpu_id) || kernel_u_killed_thread_last_descriptor_released(u, n, cpu_id),
    ensures ({
        let changed = u.thread_map.dom().filter(|t: RwLockThreadPtr| n.thread_map[t] != u.thread_map[t]);
        let thrd_ptr = kill_process_least_usize(changed);
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| n.thread_map[thrd_ptr].endpoint_descriptors[j] != u.thread_map[thrd_ptr].endpoint_descriptors[j]);
        let index = kill_process_least_from(dropped.to_iset(), 0, MAX_NUM_ENDPOINT_DESCRIPTORS as int);
        &&& changed.contains(thrd_ptr)
        &&& dropped.contains(index)
        &&& index < u.thread_map[thrd_ptr].endpoint_descriptors.len()
    }),
{
    reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_killed_thread_last_descriptor_released);
    let changed = u.thread_map.dom().filter(|t: RwLockThreadPtr| n.thread_map[t] != u.thread_map[t]);
    kill_process_nonempty_implies_least_usize_member(changed);
    let thrd_ptr = kill_process_least_usize(changed);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| n.thread_map[thrd_ptr].endpoint_descriptors[j] != u.thread_map[thrd_ptr].endpoint_descriptors[j]);
    kill_process_nonempty_implies_least_from_member(dropped, MAX_NUM_ENDPOINT_DESCRIPTORS as int);
    let index = kill_process_least_from(dropped.to_iset(), 0, MAX_NUM_ENDPOINT_DESCRIPTORS as int);
    let descriptors = u.thread_map[thrd_ptr].endpoint_descriptors;
    if index >= descriptors.len() { assert(descriptors.update(index, None) =~= descriptors); }
}

/// A table-hidden step that changes the page table of `prc_ptr` drops exactly its keys under the lowest L4 index.
pub proof fn kill_process_table_hidden_implies_lowest_l4_hidden(u: KernelU, n: KernelU, prc_ptr: RwLockProcessPtr)
    requires process_pagetable_lowest_l4_hidden(u, n, prc_ptr),
    ensures
        n.process_map[prc_ptr].pagetable != u.process_map[prc_ptr].pagetable
            ==> n.process_map[prc_ptr].pagetable == Some(kill_process_lowest_l4_hidden(u.process_map[prc_ptr].pagetable->Some_0)),
{
    reveal(process_pagetable_lowest_l4_hidden);
    let o = u.process_map[prc_ptr].pagetable->Some_0;
    let t = n.process_map[prc_ptr].pagetable->Some_0;
    let l = kill_process_lowest_l4_index(o);
    assert forall|a: VAddr| #![trigger pagetable_key_dropped(o, t, a)] pagetable_key_dropped(o, t, a) implies l == spec_v2l4index(a) as int by {
        assert(kill_process_l4_keys(o, spec_v2l4index(a) as int).contains(a));
        kill_process_member_implies_least_from_member(ISet::new(|i: int| kill_process_l4_keys(o, i) != ISet::<VAddr>::empty()), 0, usize::MAX + 1, spec_v2l4index(a) as int);
        if l < spec_v2l4index(a) as int { assert(kill_process_l4_keys(o, l) =~= ISet::<VAddr>::empty()); }
    };
    if (forall|a: VAddr| !pagetable_key_dropped(o, t, a)) {
        assert(o.mapping_4k.restrict(t.mapping_4k.dom()) =~= o.mapping_4k) by {
            assert forall|va: VAddr| #![trigger o.mapping_4k.dom().contains(va)] o.mapping_4k.dom().contains(va) implies t.mapping_4k.dom().contains(va) by { assert(!pagetable_key_dropped(o, t, va)); };
        };
        assert(o.mapping_2m.restrict(t.mapping_2m.dom()) =~= o.mapping_2m) by {
            assert forall|va: VAddr| #![trigger o.mapping_2m.dom().contains(va)] o.mapping_2m.dom().contains(va) implies t.mapping_2m.dom().contains(va) by { assert(!pagetable_key_dropped(o, t, va)); };
        };
        assert(o.mapping_1g.restrict(t.mapping_1g.dom()) =~= o.mapping_1g) by {
            assert forall|va: VAddr| #![trigger o.mapping_1g.dom().contains(va)] o.mapping_1g.dom().contains(va) implies t.mapping_1g.dom().contains(va) by { assert(!pagetable_key_dropped(o, t, va)); };
        };
        assert(o.pagetable_window_locks.restrict(t.pagetable_window_locks.dom()) =~= o.pagetable_window_locks) by {
            assert forall|w: WindowVa| #![trigger o.pagetable_window_locks.dom().contains(w)] o.pagetable_window_locks.dom().contains(w) implies t.pagetable_window_locks.dom().contains(w) by {
                assert(!pagetable_key_dropped(o, t, w.va));
            };
        };
    } else {
        assert forall|k: VAddr| #![trigger pagetable_has_key(t, k)] pagetable_has_key(t, k) implies spec_v2l4index(k) as int != l by {
            if spec_v2l4index(k) as int == l {
                assert forall|a: VAddr| #![trigger pagetable_key_dropped(o, t, a)] !pagetable_key_dropped(o, t, a) by {
                    if pagetable_key_dropped(o, t, a) { assert(spec_v2l4index(k) == spec_v2l4index(a)); }
                };
            }
        };
        assert(t.mapping_4k.dom() =~= o.mapping_4k.dom().filter(|va: VAddr| spec_v2l4index(va) as int != l)) by {
            assert forall|va: VAddr| #![trigger o.mapping_4k.dom().contains(va)] o.mapping_4k.dom().contains(va) implies (t.mapping_4k.dom().contains(va) <==> spec_v2l4index(va) as int != l) by {
                assert(pagetable_key_dropped(o, t, va) || pagetable_has_key(t, va));
            };
        };
        assert(t.mapping_2m.dom() =~= o.mapping_2m.dom().filter(|va: VAddr| spec_v2l4index(va) as int != l)) by {
            assert forall|va: VAddr| #![trigger o.mapping_2m.dom().contains(va)] o.mapping_2m.dom().contains(va) implies (t.mapping_2m.dom().contains(va) <==> spec_v2l4index(va) as int != l) by {
                assert(pagetable_key_dropped(o, t, va) || pagetable_has_key(t, va));
            };
        };
        assert(t.mapping_1g.dom() =~= o.mapping_1g.dom().filter(|va: VAddr| spec_v2l4index(va) as int != l)) by {
            assert forall|va: VAddr| #![trigger o.mapping_1g.dom().contains(va)] o.mapping_1g.dom().contains(va) implies (t.mapping_1g.dom().contains(va) <==> spec_v2l4index(va) as int != l) by {
                assert(pagetable_key_dropped(o, t, va) || pagetable_has_key(t, va));
            };
        };
        assert(t.pagetable_window_locks.dom() =~= o.pagetable_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) as int != l)) by {
            assert forall|w: WindowVa| #![trigger o.pagetable_window_locks.dom().contains(w)] o.pagetable_window_locks.dom().contains(w)
                implies (t.pagetable_window_locks.dom().contains(w) <==> spec_v2l4index(w.va) as int != l) by {
                assert(w == WindowVa { va: w.va }); assert(pagetable_key_dropped(o, t, w.va) || pagetable_has_key(t, w.va));
            };
        };
    }
}

/// An IOMMU leaf step of `prc_ptr` removes the least mapped IOVA of its IOMMU table.
pub proof fn kill_process_iommu_leaf_removed_implies_least_iova_removed(u: KernelU, n: KernelU, prc_ptr: RwLockProcessPtr)
    requires process_iommu_leaf_removed(u, n, prc_ptr),
    ensures ({
        let iommu_table = u.process_map[prc_ptr].iommu_table->Some_0;
        let m = iommu_table.mapping_4k;
        n.process_map[prc_ptr] == (ProcessU { iommu_table: Some(PageTableU { mapping_4k: m.remove(kill_process_least_usize(m.dom())), ..iommu_table }), ..u.process_map[prc_ptr] })
    }),
{
    let iommu_table = u.process_map[prc_ptr].iommu_table->Some_0;
    let m = iommu_table.mapping_4k;
    let kept = n.process_map[prc_ptr].iommu_table->Some_0.mapping_4k.dom();
    let removed = m.dom().difference(kept);
    kill_process_nonempty_implies_least_usize_member(removed);
    let r = kill_process_least_usize(removed);
    kill_process_member_implies_least_usize_member(m.dom(), r);
    let l = kill_process_least_usize(m.dom());
    assert forall|x: VAddr| #![trigger removed.contains(x)] removed.contains(x) implies x == r by { assert(m.dom().contains(x) && x <= r && r <= x); };
    assert forall|x: VAddr| #![trigger m.dom().contains(x)] m.dom().contains(x) implies (kept.contains(x) <==> x != l) by {
        if !kept.contains(x) { assert(removed.contains(x)); }
    };
    assert(m.restrict(kept) =~= m.remove(l));
}

/// Entering a process kill on a cpu of `a` locks the cpu and its running process and thread, and marks a child of that
/// process, which shares its container, so it leaves the view of `b` unchanged.
pub proof fn kill_process_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, child_index: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_enter_step_pre(old_u, cpu_id, child_index),
        kill_process_enter_step(old_u, new_u, cpu_id, child_index),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_children_wf);
    let process = old_u.process_map[old_u.cpu_array[cpu_id as int].current_process->Some_0];
    assert(process.children.contains(process.children[child_index as int]));
}

/// Equal views of `b` and the same process kill entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn kill_process_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    child_index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_enter_step_pre(u1, cpu_id, child_index), kill_process_enter_step(u1, n1, cpu_id, child_index),
        kill_process_enter_step_pre(u2, cpu_id, child_index), kill_process_enter_step(u2, n2, cpu_id, child_index),
        step_choice(StepLabel::KillProcessEnter { child_index }, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessEnter { child_index }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessEnter { child_index }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let prc_ptr = cpu.current_process->Some_0;
        let thrd_ptr = cpu.current_thread->Some_0;
        let child_ptr = v.processes[prc_ptr].children[child_index as int];
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })),
            processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.processes[prc_ptr] })
                .insert(child_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, killed: true, ..v.processes[child_ptr] }),
            threads: v.threads.insert(thrd_ptr, ThreadU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: kill_process_progress(child_ptr, KillStage::Walk), ..v.threads[thrd_ptr]
            }),
            ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        let process = u1.process_map[u1.cpu_array[cpu_id as int].current_process->Some_0];
        reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_children_wf);
        assert(process.children.contains(process.children[child_index as int]));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        let process = u2.process_map[u2.cpu_array[cpu_id as int].current_process->Some_0];
        reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_children_wf);
        assert(process.children.contains(process.children[child_index as int]));
    };
}

/// The step of `kill_process_enter_step_lr` preserves isolation.
pub proof fn kill_process_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, child_index: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_enter_step_pre(old_u, cpu_id, child_index),
        kill_process_enter_step(old_u, new_u, cpu_id, child_index),
    ensures isolated(new_u, a, b),
{
    assert({
        &&& new_u.process_map.dom() =~= old_u.process_map.dom() && new_u.thread_map.dom() =~= old_u.thread_map.dom()
        &&& new_u.container_map == old_u.container_map && new_u.endpoint_map == old_u.endpoint_map
        &&& forall|p: RwLockProcessPtr| #![trigger new_u.process_map[p]] new_u.process_map[p].owning_container == old_u.process_map[p].owning_container
            && new_u.process_map[p].pagetable == old_u.process_map[p].pagetable && new_u.process_map[p].iommu_table == old_u.process_map[p].iommu_table
        &&& forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]] new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container
            && new_u.thread_map[t].state == old_u.thread_map[t].state
    }) by { reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Descending from the target of a process kill on a cpu of `a`, which lies in `a`, marks a child of the target, which
/// shares its container, so it leaves the view of `b` unchanged.
pub proof fn kill_process_mark_child_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_mark_child_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_mark_child_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_children_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
    assert(target.children.contains(target.children[0]));
}

/// Equal views of `b` and the same descent of a process kill into a child, taken by a cpu of `b` in both states, give equal views
/// of `b` afterwards.
pub proof fn kill_process_mark_child_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_mark_child_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_mark_child_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessMarkChild, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessMarkChild, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessMarkChild, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let killer = v.threads[killer_ptr];
        let child_ptr = v.processes[kill_process_record_of(killer.syscall_progress->Some_0).0].children[0];
        DomainView {
            processes: v.processes.insert(child_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, killed: true, ..v.processes[child_ptr] }),
            threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, child_ptr, KillStage::Walk)), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        let target = u1.process_map[kill_process_target(u1, cpu_id)];
        reveal(kill_process_mark_child_step); reveal(kernel_u_process_children_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        assert(target.children.contains(target.children[0]));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        let target = u2.process_map[kill_process_target(u2, cpu_id)];
        reveal(kill_process_mark_child_step); reveal(kernel_u_process_children_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        assert(target.children.contains(target.children[0]));
    };
}

/// The step of `kill_process_mark_child_step_lr` preserves isolation.
pub proof fn kill_process_mark_child_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_mark_child_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_mark_child_step); assert(old_u.thread_map.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Turning the first thread of the target of a process kill on a cpu of `a`, which lies in `a`, into a dangling thread
/// changes only the target and that thread, which shares its container, so it leaves the view of `b` unchanged.
pub proof fn kill_process_dangling_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_make_dangling_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_make_dangling_step); reveal(kernel_u_process_threads_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
    assert(target.owned_threads.contains(target.owned_threads[0]));
}

/// Equal views of `b` and the same turn of a thread of a process kill's target into a dangling thread, taken by a cpu of `b` in
/// both states, give equal views of `b` afterwards.
pub proof fn kill_process_dangling_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_make_dangling_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_make_dangling_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDangling, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDangling, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDangling, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thread->Some_0].syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        let victim_ptr = target.owned_threads[0];
        let victim = v.threads[victim_ptr];
        DomainView {
            processes: v.processes.insert(prc_ptr, kill_process_absorb_thread(target, victim_ptr, victim)),
            threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::DANGLING, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim }), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        let target = u1.process_map[kill_process_target(u1, cpu_id)];
        reveal(kill_process_make_dangling_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        assert(target.owned_threads.contains(target.owned_threads[0]));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        let target = u2.process_map[kill_process_target(u2, cpu_id)];
        reveal(kill_process_make_dangling_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        assert(target.owned_threads.contains(target.owned_threads[0]));
    };
}

/// The step of `kill_process_dangling_step_lr` preserves isolation.
pub proof fn kill_process_dangling_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_make_dangling_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_make_dangling_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Marking the first thread of the target of a process kill on a cpu of `a`, which lies in `a`, changes only that
/// thread, which shares the target's container, and the killer, so it leaves the view of `b` unchanged.
pub proof fn kill_process_mark_thread_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_mark_thread_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_mark_thread_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
    assert(target.owned_threads.contains(target.owned_threads[0]));
}

/// Equal views of `b` and the same marking of a thread of a process kill's target, taken by a cpu of `b` in both states, give
/// equal views of `b` afterwards.
pub proof fn kill_process_mark_thread_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_mark_thread_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_mark_thread_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessMarkThread, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessMarkThread, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessMarkThread, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let killer = v.threads[killer_ptr];
        let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
        let victim_ptr = v.processes[prc_ptr].owned_threads[0];
        DomainView {
            threads: v.threads.insert(victim_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, killed: true, ..v.threads[victim_ptr] })
                .insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Thread { thread: victim_ptr })), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        let target = u1.process_map[kill_process_target(u1, cpu_id)];
        reveal(kill_process_mark_thread_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        assert(target.owned_threads.contains(target.owned_threads[0]));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        let target = u2.process_map[kill_process_target(u2, cpu_id)];
        reveal(kill_process_mark_thread_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        assert(target.owned_threads.contains(target.owned_threads[0]));
    };
}

/// The step of `kill_process_mark_thread_step_lr` preserves isolation.
pub proof fn kill_process_mark_thread_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_mark_thread_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_mark_thread_step); assert(old_u.thread_map.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Dequeuing the marked victim of a process kill on a cpu of `a` from a scheduler shard changes only the victim, a thread
/// of the target in `a`, and its container, so it leaves the view of `b` unchanged.
pub proof fn kill_process_dequeue_scheduled_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_kill_scheduled_victim_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_kill_scheduled_victim_step); reveal(kernel_u_process_threads_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same dequeue of a process kill's victim from a scheduler shard, taken by a cpu of `b` in both
/// states, give equal views of `b` afterwards.
pub proof fn kill_process_dequeue_scheduled_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_kill_scheduled_victim_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_kill_scheduled_victim_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDequeueScheduled, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDequeueScheduled, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDequeueScheduled, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let victim_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thread->Some_0].syscall_progress->Some_0).1->Thread_thread;
        let victim = v.threads[victim_ptr];
        let shard = victim.state->SCHEDULED_cpu_id;
        let container = v.containers[victim.owning_container];
        DomainView {
            containers: v.containers.insert(victim.owning_container, ContainerU {
                scheduler: container.scheduler.update(shard as int, container.scheduler[shard as int].remove_value(victim_ptr)), ..container
            }),
            threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, error_code: None, ..victim }), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kill_process_kill_scheduled_victim_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kill_process_kill_scheduled_victim_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
    };
}

/// The step of `kill_process_dequeue_scheduled_step_lr` preserves isolation.
pub proof fn kill_process_dequeue_scheduled_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_kill_scheduled_victim_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_kill_scheduled_victim_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Dequeuing the marked victim of a process kill on a cpu of `a` from the queue of its endpoint changes only the victim, a
/// thread of the target in `a`, and that endpoint. The endpoint queues a thread of `a`, so no thread of `b` holds it, and
/// it belongs to a container of one of its holders or an ancestor of it, so `b` does not own it either.
pub proof fn kill_process_dequeue_endpoint_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_kill_waiting_victim_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_kill_waiting_victim_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf);
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_wait_wf); reveal(kernel_u_endpoint_holder_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    let victim_ptr = kill_process_stage(old_u, cpu_id)->Thread_thread;
    let ep_ptr = old_u.thread_map[victim_ptr].blocking_endpoint_ptr->Some_0;
    let endpoint = old_u.endpoint_map[ep_ptr];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
    assert(old_u.thread_map[victim_ptr].owning_container == target.owning_container);
    assert(endpoint.queue.contains(victim_ptr));
    endpoint.queue.index_of_first_ensures(victim_ptr);
    let j = endpoint.queue.index_of_first(victim_ptr)->Some_0;
    assert forall|h: (RwLockThreadPtr, EndpointIdx)| #![trigger endpoint.owning_threads.contains(h)] endpoint.owning_threads.contains(h)
        implies !in_domain(old_u, b, endpoint.owning_container) by {
        let holder = old_u.thread_map[h.0].owning_container;
        assert(h == (h.0, h.1));
        assert(endpoint.queue[j] == victim_ptr);
        assert(old_u.thread_map[h.0].endpoint_descriptors[h.1 as int] == Some(ep_ptr));
        assert(!in_domain(old_u, b, holder));
        if in_domain(old_u, b, endpoint.owning_container) && endpoint.owning_container != holder && endpoint.owning_container != b {
            reveal(kernel_u_container_tree_wf);
            assert(old_u.container_map[endpoint.owning_container].uppertree_seq.contains(b));
            assert(old_u.container_map[holder].uppertree_seq.contains(endpoint.owning_container));
            assert(old_u.container_map[holder].uppertree_seq.contains(b));
        }
    };
    if in_domain(old_u, b, endpoint.owning_container) { assert(endpoint.owning_threads =~= Set::<(RwLockThreadPtr, EndpointIdx)>::empty()); }
    assert forall|t: RwLockThreadPtr, i: int| #![trigger old_u.thread_map[t].endpoint_descriptors[i]]
        old_u.thread_map.dom().contains(t) && in_domain(old_u, b, old_u.thread_map[t].owning_container) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
        implies old_u.thread_map[t].endpoint_descriptors[i] != Some(ep_ptr) by {
        if old_u.thread_map[t].endpoint_descriptors[i] == Some(ep_ptr) {
            assert(endpoint.owning_threads.contains((t, i as EndpointIdx)));
            assert(endpoint.queue[j] == victim_ptr);
        }
    };
}

/// Equal views of `b` and the same dequeue of a process kill's victim from an endpoint queue, taken by a cpu of `b` in both
/// states, give equal views of `b` afterwards. The endpoint may lie outside `b`; the view holds it wherever a thread of `b` holds it.
pub proof fn kill_process_dequeue_endpoint_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_kill_waiting_victim_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_kill_waiting_victim_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDequeueEndpoint, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDequeueEndpoint, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDequeueEndpoint, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let victim_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thread->Some_0].syscall_progress->Some_0).1->Thread_thread;
        let victim = v.threads[victim_ptr];
        let ep_ptr = victim.blocking_endpoint_ptr->Some_0;
        DomainView {
            threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, blocking_endpoint_ptr: None, ..victim }),
            endpoints: if v.endpoints.dom().contains(ep_ptr) {
                v.endpoints.insert(ep_ptr, EndpointU { queue: v.endpoints[ep_ptr].queue.remove_value(victim_ptr), ..v.endpoints[ep_ptr] })
            } else { v.endpoints },
            held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
                if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) {
                    Some(EndpointU { queue: v.held_endpoints[t][i]->Some_0.queue.remove_value(victim_ptr), ..v.held_endpoints[t][i]->Some_0 })
                } else { v.held_endpoints[t][i] })),
            ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kill_process_kill_waiting_victim_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kill_process_kill_waiting_victim_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
    };
}

/// The step of `kill_process_dequeue_endpoint_step_lr` preserves isolation: the endpoint's queue only shrinks.
pub proof fn kill_process_dequeue_endpoint_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_kill_waiting_victim_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_kill_waiting_victim_step); reveal(kernel_u_endpoint_ownership_wf);
    let victim_ptr = kill_process_stage(old_u, cpu_id)->Thread_thread;
    let ep_ptr = old_u.thread_map[victim_ptr].blocking_endpoint_ptr->Some_0;
    let queue = old_u.endpoint_map[ep_ptr].queue;
    queue.index_of_first_ensures(victim_ptr);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Forcing the cpu running the marked victim of a process kill on a cpu of `a` to idle changes only the victim, a thread
/// of the target in `a`, and that cpu, which shares the victim's container, so it leaves the view of `b` unchanged.
pub proof fn kill_process_cpu_to_idle_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_kill_running_victim_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_kill_running_victim_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_running_thread_cpu_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same forcing of the cpu running a process kill's victim to idle, taken by a cpu of `b` in both
/// states, give equal views of `b` afterwards.
pub proof fn kill_process_cpu_to_idle_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_kill_running_victim_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_kill_running_victim_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessCpuToIdle, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessCpuToIdle, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessCpuToIdle, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let victim_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thread->Some_0].syscall_progress->Some_0).1->Thread_thread;
        let victim = v.threads[victim_ptr];
        let remote = victim.state->RUNNING_cpu_id;
        DomainView {
            cpus: v.cpus.update(remote as int, Some(CpuU {
                state: CpuState::Idle, op: CpuOpState::Idle, current_process: None, current_thread: None, ..v.cpus[remote as int]->Some_0
            })),
            threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, ..victim }), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kill_process_kill_running_victim_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_running_thread_cpu_wf);
        kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kill_process_kill_running_victim_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_running_thread_cpu_wf);
        kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
    };
}

/// The step of `kill_process_cpu_to_idle_step_lr` preserves isolation.
pub proof fn kill_process_cpu_to_idle_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_kill_running_victim_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_kill_running_victim_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Killing the marked zombie victim of a process kill on a cpu of `a` changes only the victim, a thread of the target in
/// `a`, so it leaves the view of `b` unchanged.
pub proof fn kill_process_zombie_victim_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_kill_zombie_victim_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_kill_zombie_victim_step); reveal(kernel_u_process_threads_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same kill of a process kill's zombie victim, taken by a cpu of `b` in both states, give equal views
/// of `b` afterwards.
pub proof fn kill_process_zombie_victim_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_kill_zombie_victim_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_kill_zombie_victim_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessZombieVictim, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessZombieVictim, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessZombieVictim, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let victim_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thread->Some_0].syscall_progress->Some_0).1->Thread_thread;
        DomainView { threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, ..v.threads[victim_ptr] }), ..v }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kill_process_kill_zombie_victim_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kill_process_kill_zombie_victim_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
    };
}

/// The step of `kill_process_zombie_victim_step_lr` preserves isolation.
pub proof fn kill_process_zombie_victim_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_kill_zombie_victim_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_kill_zombie_victim_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
}

/// Unlinking the killed victim of a process kill on a cpu of `a` from the target, which lies in `a`, changes only the
/// target, the victim, which shares its container, and the killer, so it leaves the view of `b` unchanged.
pub proof fn kill_process_unlink_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_unlink_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_unlink_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same unlink of a process kill's victim, taken by a cpu of `b` in both states, give equal views of
/// `b` afterwards.
pub proof fn kill_process_unlink_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_unlink_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_unlink_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessUnlink, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessUnlink, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessUnlink, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let killer = v.threads[killer_ptr];
        let (prc_ptr, stage) = kill_process_record_of(killer.syscall_progress->Some_0);
        let victim_ptr = stage->Thread_thread;
        let victim = v.threads[victim_ptr];
        DomainView {
            processes: v.processes.insert(prc_ptr, kill_process_absorb_thread(v.processes[prc_ptr], victim_ptr, victim)),
            threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim })
                .insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Walk)), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kill_process_unlink_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kill_process_unlink_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
    };
}

/// The step of `kill_process_unlink_step_lr` preserves isolation.
pub proof fn kill_process_unlink_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_unlink_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_unlink_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A killed thread of the target's container in `a` releasing one descriptor of a process kill on a cpu of `a` changes
/// only that thread and the endpoint it held, which `b` neither owns nor holds, so it leaves the view of `b` unchanged.
pub proof fn kill_process_descriptor_dropped_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_endpoint_ownership_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let container = old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[container].uppertree_seq.contains(a));
        }
    };
    let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
        let thread = old_u.thread_map[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != thread.endpoint_descriptors[j]);
        assert forall|index: int| #![trigger dropped.contains(index)] dropped.contains(index) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
            let ep_ptr = thread.endpoint_descriptors[index]->Some_0;
            assert forall|t2: RwLockThreadPtr, i: int| #![trigger old_u.thread_map[t2].endpoint_descriptors[i]]
                old_u.thread_map.dom().contains(t2) && in_domain(old_u, b, old_u.thread_map[t2].owning_container) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
                implies old_u.thread_map[t2].endpoint_descriptors[i] != Some(ep_ptr) by {
                if old_u.thread_map[t2].endpoint_descriptors[i] == Some(ep_ptr) { assert(old_u.endpoint_map[ep_ptr].owning_threads.contains((t2, i as EndpointIdx))); }
            };
        };
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The view of `b` after a killed thread of `b` releases one descriptor in a process kill, from its view `v` before and the thread
/// and descriptor `choice` the step takes. The endpoint may lie outside `b`; the view holds it wherever a thread of `b` holds it.
#[verifier::opaque]
pub open spec fn kill_process_descriptor_dropped_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let thrd_ptr = choice->Reclaim_0;
    let index = choice->Reclaim_1;
    let thread = v.threads[thrd_ptr];
    let ep_ptr = thread.endpoint_descriptors[index]->Some_0;
    DomainView {
        threads: v.threads.insert(thrd_ptr, ThreadU { endpoint_descriptors: thread.endpoint_descriptors.update(index, None), ..thread }),
        endpoints: if v.endpoints.dom().contains(ep_ptr) {
            v.endpoints.insert(ep_ptr, EndpointU { owning_threads: v.endpoints[ep_ptr].owning_threads.remove((thrd_ptr, index as EndpointIdx)), ..v.endpoints[ep_ptr] })
        } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
            if t == thrd_ptr && i == index { None } else if v.threads[t].endpoint_descriptors[i] == Some(ep_ptr) {
                Some(EndpointU { owning_threads: v.held_endpoints[t][i]->Some_0.owning_threads.remove((thrd_ptr, index as EndpointIdx)), ..v.held_endpoints[t][i]->Some_0 })
            } else { v.held_endpoints[t][i] })),
        ..v
    }
}

/// The view of `b` after a killed thread releases one descriptor in a process kill on a cpu of `b` is
/// `kill_process_descriptor_dropped_post_view` of its view before.
pub proof fn kill_process_descriptor_dropped_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), killed_thread_reclaim_within_container(u, n, cpu_id, u.process_map[kill_process_target(u, cpu_id)].owning_container),
        kernel_u_killed_thread_descriptor_dropped(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_descriptor_dropped_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessDescriptorDropped, u, n, cpu_id, b)),
{
    let choice = step_choice(StepLabel::KillProcessDescriptorDropped, u, n, cpu_id, b);
    let thrd_ptr = choice->Reclaim_0;
    let index = choice->Reclaim_1;
    let thread = u.thread_map[thrd_ptr];
    let ep_ptr = thread.endpoint_descriptors[index]->Some_0;
    let endpoint = u.endpoint_map[ep_ptr];
    kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(u, n, cpu_id);
    kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    assert(u.endpoint_map.dom().contains(ep_ptr) && n == (KernelU {
        thread_map: u.thread_map.insert(thrd_ptr, ThreadU { endpoint_descriptors: thread.endpoint_descriptors.update(index, None), ..thread }),
        endpoint_map: u.endpoint_map.insert(ep_ptr, EndpointU { owning_threads: endpoint.owning_threads.remove((thrd_ptr, index as EndpointIdx)), ..endpoint }),
        ..u
    })) by { reveal(kernel_u_killed_thread_descriptor_dropped); };
    assert(domain_view(n, b) =~~= kill_process_descriptor_dropped_post_view(domain_view(u, b), cpu_id, choice)) by { reveal(kill_process_descriptor_dropped_post_view); };
}

/// Equal views of `b` and the same descriptor release of a killed thread, taken by a cpu of `b` in both states for the same thread,
/// give equal views of `b` afterwards.
pub proof fn kill_process_descriptor_dropped_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.process_map[kill_process_target(u1, cpu_id)].owning_container),
        kernel_u_killed_thread_descriptor_dropped(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.process_map[kill_process_target(u2, cpu_id)].owning_container),
        kernel_u_killed_thread_descriptor_dropped(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDescriptorDropped, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDescriptorDropped, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDescriptorDropped, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_descriptor_dropped_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_descriptor_dropped_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `kill_process_descriptor_dropped_step_lr` preserves isolation: the endpoint only loses a holder.
pub proof fn kill_process_descriptor_dropped_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_endpoint_ownership_wf);
    let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let thread = old_u.thread_map[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != thread.endpoint_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies memory_iso(new_u, a, b) by {
            process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
            memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Waking the caller of a killed thread of the target's container in `a`, in a process kill on a cpu of `a`, changes only
/// those two threads and the scheduler of the caller's container, the target's container, so it leaves the view of `b`
/// unchanged.
pub proof fn kill_process_caller_woken_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_killed_thread_caller_woken);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let container = old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[container].uppertree_seq.contains(a));
        }
    };
    let woken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is WAITING_REPLY && new_u.thread_map[t].state is SCHEDULED);
    assert forall|caller_ptr: RwLockThreadPtr| #![trigger woken.contains(caller_ptr)] woken.contains(caller_ptr) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {};
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The view of `b` after the caller of a killed thread of `b` is woken in a process kill on cpu `cpu_id`, from its view `v` before
/// and the killed thread `choice` the step takes.
#[verifier::opaque]
pub open spec fn kill_process_caller_woken_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let thrd_ptr = choice->Reclaim_0;
    let thread = v.threads[thrd_ptr];
    let caller_ptr = thread.caller->Some_0;
    let caller = v.threads[caller_ptr];
    let container = v.containers[caller.owning_container];
    DomainView {
        containers: v.containers.insert(caller.owning_container, ContainerU {
            scheduler: container.scheduler.update(cpu_id as int, container.scheduler[cpu_id as int].push(caller_ptr)), ..container
        }),
        threads: v.threads.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(callee_exited_result(caller.state)), ..caller
        }),
        ..v
    }
}

/// The view of `b` after the caller of a killed thread is woken in a process kill on a cpu of `b` is
/// `kill_process_caller_woken_post_view` of its view before.
pub proof fn kill_process_caller_woken_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), killed_thread_reclaim_within_container(u, n, cpu_id, u.process_map[kill_process_target(u, cpu_id)].owning_container),
        kernel_u_killed_thread_caller_woken(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_caller_woken_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessCallerWoken, u, n, cpu_id, b)),
{
    let woken = u.thread_map.dom().filter(|t: RwLockThreadPtr| u.thread_map[t].state is WAITING_REPLY && n.thread_map[t].state is SCHEDULED);
    let caller_ptr = kill_process_least_usize(woken);
    let caller = u.thread_map[caller_ptr];
    let thrd_ptr = caller.callee->Some_0;
    let thread = u.thread_map[thrd_ptr];
    let container = u.container_map[caller.owning_container];
    assert(woken.len() == 1) by { reveal(kernel_u_killed_thread_caller_woken); };
    kill_process_nonempty_implies_least_usize_member(woken);
    kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    assert(u.thread_map.dom().contains(thrd_ptr) && thread.caller == Some(caller_ptr) && thread.state is KILLED && n == (KernelU {
        container_map: u.container_map.insert(caller.owning_container, ContainerU {
            scheduler: container.scheduler.update(cpu_id as int, container.scheduler[cpu_id as int].push(caller_ptr)), ..container
        }),
        thread_map: u.thread_map.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, error_code: Some(callee_exited_result(caller.state)), ..caller
        }),
        ..u
    })) by { reveal(kernel_u_killed_thread_caller_woken); };
    assert(domain_view(n, b) =~~= kill_process_caller_woken_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessCallerWoken, u, n, cpu_id, b))) by {
        reveal(kill_process_caller_woken_post_view);
    };
}

/// Equal views of `b` and the same wake of a killed thread's caller, taken by a cpu of `b` in both states for the same killed
/// thread, give equal views of `b` afterwards.
pub proof fn kill_process_caller_woken_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.process_map[kill_process_target(u1, cpu_id)].owning_container),
        kernel_u_killed_thread_caller_woken(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.process_map[kill_process_target(u2, cpu_id)].owning_container),
        kernel_u_killed_thread_caller_woken(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessCallerWoken, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessCallerWoken, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessCallerWoken, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_caller_woken_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_caller_woken_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `kill_process_caller_woken_step_lr` preserves isolation.
pub proof fn kill_process_caller_woken_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_caller_woken);
    let woken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is WAITING_REPLY && new_u.thread_map[t].state is SCHEDULED);
    assert forall|t: RwLockThreadPtr| #![trigger woken.contains(t)] woken.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Taking over the dangling caller of a killed thread of the target's container in `a`, in a process kill on a cpu of
/// `a`, changes only those two threads, so it leaves the view of `b` unchanged.
pub proof fn kill_process_caller_taken_over_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_killed_thread_dangling_caller_taken_over(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_killed_thread_dangling_caller_taken_over);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let container = old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[container].uppertree_seq.contains(a));
        }
    };
    let taken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is DANGLING && new_u.thread_map[t].state is KILLED);
    assert forall|caller_ptr: RwLockThreadPtr| #![trigger taken.contains(caller_ptr)] taken.contains(caller_ptr) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {};
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(taken =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same takeover of a killed thread's dangling caller, taken by a cpu of `b` in both states for the
/// same killed thread, give equal views of `b` afterwards.
pub proof fn kill_process_caller_taken_over_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.process_map[kill_process_target(u1, cpu_id)].owning_container),
        kernel_u_killed_thread_dangling_caller_taken_over(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.process_map[kill_process_target(u2, cpu_id)].owning_container),
        kernel_u_killed_thread_dangling_caller_taken_over(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessCallerTakenOver, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessCallerTakenOver, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessCallerTakenOver, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let thrd_ptr = choice->Reclaim_0;
        let thread = v.threads[thrd_ptr];
        let caller_ptr = thread.caller->Some_0;
        DomainView {
            threads: v.threads.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_ptr, ThreadU {
                state: ThreadState::KILLED, callee: None, lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.threads[caller_ptr]
            }),
            ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillProcessCallerTakenOver, u1, n1, cpu_id, b))) by {
        reveal(kernel_u_killed_thread_dangling_caller_taken_over); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u1.thread_map.dom().filter(|t: RwLockThreadPtr| u1.thread_map[t].state is DANGLING && n1.thread_map[t].state is KILLED));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillProcessCallerTakenOver, u2, n2, cpu_id, b))) by {
        reveal(kernel_u_killed_thread_dangling_caller_taken_over); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u2.thread_map.dom().filter(|t: RwLockThreadPtr| u2.thread_map[t].state is DANGLING && n2.thread_map[t].state is KILLED));
    };
}

/// The step of `kill_process_caller_taken_over_step_lr` preserves isolation.
pub proof fn kill_process_caller_taken_over_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_killed_thread_dangling_caller_taken_over(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_dangling_caller_taken_over);
    let taken = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| old_u.thread_map[t].state is DANGLING && new_u.thread_map[t].state is KILLED);
    assert forall|t: RwLockThreadPtr| #![trigger taken.contains(t)] taken.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(taken =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Reclaiming a killed dangling thread of the target's container in `a`, in a process kill on a cpu of `a`, removes that
/// thread from its container and refunds its page to the container owning the page, which is that container, so it
/// leaves the view of `b` unchanged.
pub proof fn kill_process_dangling_reclaimed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_u_object_page_owner_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let container = old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[container].uppertree_seq.contains(a));
        }
    };
    let removed = old_u.thread_map.dom().difference(new_u.thread_map.dom());
    assert forall|dangling_ptr: RwLockThreadPtr| #![trigger removed.contains(dangling_ptr)] removed.contains(dangling_ptr) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {};
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same reclaim of a killed dangling thread, taken by a cpu of `b` in both states for the same thread,
/// give equal views of `b` afterwards.
pub proof fn kill_process_dangling_reclaimed_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.process_map[kill_process_target(u1, cpu_id)].owning_container),
        kernel_u_dangling_thread_reclaimed(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.process_map[kill_process_target(u2, cpu_id)].owning_container),
        kernel_u_dangling_thread_reclaimed(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDanglingReclaimed, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDanglingReclaimed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDanglingReclaimed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let dangling_ptr = choice->Reclaim_0;
        let dangling = v.threads[dangling_ptr];
        DomainView {
            containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_threads: if c == dangling.owning_container { v.containers[c].owned_threads.remove(dangling_ptr) } else { v.containers[c].owned_threads },
                quota_4k: if v.containers[c].owned_pages.contains(dangling_ptr) { (v.containers[c].quota_4k + 1) as usize } else { v.containers[c].quota_4k },
                ..v.containers[c]
            }),
            threads: v.threads.remove(dangling_ptr), held_endpoints: v.held_endpoints.remove(dangling_ptr), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillProcessDanglingReclaimed, u1, n1, cpu_id, b))) by {
        reveal(kernel_u_dangling_thread_reclaimed); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u1.thread_map.dom().difference(n1.thread_map.dom()));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillProcessDanglingReclaimed, u2, n2, cpu_id, b))) by {
        reveal(kernel_u_dangling_thread_reclaimed); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u2.thread_map.dom().difference(n2.thread_map.dom()));
    };
}

/// The step of `kill_process_dangling_reclaimed_step_lr` preserves isolation. The reclaimed thread holds no endpoint in
/// the well-formed state after the step, and no rendezvous peer is the reclaimed thread.
pub proof fn kill_process_dangling_reclaimed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        kernel_u_ownership_wf(new_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_u_endpoint_ownership_wf);
    let removed = old_u.thread_map.dom().difference(new_u.thread_map.dom());
    assert forall|t: RwLockThreadPtr| #![trigger removed.contains(t)] removed.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// A killed thread of the target's container in `a` releasing the last reference of an endpoint, in a process kill on a
/// cpu of `a`, changes only that thread and removes the endpoint, which `b` neither owns nor holds, refunding its page to
/// the endpoint's owner, so it leaves the view of `b` unchanged.
pub proof fn kill_process_endpoint_released_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_killed_thread_last_descriptor_released(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_object_page_owner_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let container = old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[container].uppertree_seq.contains(a));
        }
    };
    let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
        let thread = old_u.thread_map[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != thread.endpoint_descriptors[j]);
        assert forall|index: int| #![trigger dropped.contains(index)] dropped.contains(index) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
            let ep_ptr = thread.endpoint_descriptors[index]->Some_0;
            assert forall|t2: RwLockThreadPtr, i: int| #![trigger old_u.thread_map[t2].endpoint_descriptors[i]]
                old_u.thread_map.dom().contains(t2) && in_domain(old_u, b, old_u.thread_map[t2].owning_container) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
                implies old_u.thread_map[t2].endpoint_descriptors[i] != Some(ep_ptr) by {
                if old_u.thread_map[t2].endpoint_descriptors[i] == Some(ep_ptr) { assert(old_u.endpoint_map[ep_ptr].owning_threads.contains((t2, i as EndpointIdx))); }
            };
        };
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// An endpoint that thread `thrd_ptr` releases at descriptor `index` is held at no other descriptor.
pub proof fn kill_process_endpoint_released_implies_no_other_holder(u: KernelU, n: KernelU, thrd_ptr: RwLockThreadPtr, index: int)
    requires kernel_u_endpoint_ownership_wf(u), kernel_u_endpoint_released(u, n, thrd_ptr, index), 0 <= index < MAX_NUM_ENDPOINT_DESCRIPTORS,
    ensures
        forall|t: RwLockThreadPtr, i: int| #![trigger u.thread_map[t].endpoint_descriptors[i]]
            u.thread_map.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS && (t != thrd_ptr || i != index)
            ==> u.thread_map[t].endpoint_descriptors[i] != u.thread_map[thrd_ptr].endpoint_descriptors[index],
{
    reveal(kernel_u_endpoint_released); reveal(kernel_u_endpoint_ownership_wf);
    let ep_ptr = u.thread_map[thrd_ptr].endpoint_descriptors[index]->Some_0;
    assert forall|t: RwLockThreadPtr, i: int| #![trigger u.thread_map[t].endpoint_descriptors[i]]
        u.thread_map.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS && (t != thrd_ptr || i != index)
        implies u.thread_map[t].endpoint_descriptors[i] != u.thread_map[thrd_ptr].endpoint_descriptors[index] by {
        if u.thread_map[t].endpoint_descriptors[i] == Some(ep_ptr) { assert(u.endpoint_map[ep_ptr].owning_threads.contains((t, i as EndpointIdx))); }
    };
}

/// Equal views of `b` and the same release of an endpoint by a killed thread, taken by a cpu of `b` in both states for the same
/// thread, give equal views of `b` afterwards. The endpoint may lie outside `b`; only the releasing thread holds it.
pub proof fn kill_process_endpoint_released_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.process_map[kill_process_target(u1, cpu_id)].owning_container),
        kernel_u_killed_thread_last_descriptor_released(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.process_map[kill_process_target(u2, cpu_id)].owning_container),
        kernel_u_killed_thread_last_descriptor_released(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessEndpointReleased, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessEndpointReleased, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessEndpointReleased, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let thrd_ptr = choice->Reclaim_0;
        let index = choice->Reclaim_1;
        let thread = v.threads[thrd_ptr];
        let ep_ptr = thread.endpoint_descriptors[index]->Some_0;
        let endpoint = v.held_endpoints[thrd_ptr][index]->Some_0;
        DomainView {
            containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_endpoints: if c == endpoint.owning_container { v.containers[c].owned_endpoints.remove(ep_ptr) } else { v.containers[c].owned_endpoints },
                quota_4k: if v.containers[c].owned_pages.contains(ep_ptr) { (v.containers[c].quota_4k + 1) as usize } else { v.containers[c].quota_4k },
                ..v.containers[c]
            }),
            threads: v.threads.insert(thrd_ptr, ThreadU { endpoint_descriptors: thread.endpoint_descriptors.update(index, None), ..thread }),
            endpoints: v.endpoints.remove(ep_ptr), held_endpoints: v.held_endpoints.insert(thrd_ptr, v.held_endpoints[thrd_ptr].update(index, None)), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillProcessEndpointReleased, u1, n1, cpu_id, b))) by {
        let choice = step_choice(StepLabel::KillProcessEndpointReleased, u1, n1, cpu_id, b);
        reveal(kernel_u_killed_thread_last_descriptor_released); kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(u1, n1, cpu_id);
        kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b); kill_process_endpoint_released_implies_no_other_holder(u1, n1, choice->Reclaim_0, choice->Reclaim_1);
        reveal(kernel_u_endpoint_released);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillProcessEndpointReleased, u2, n2, cpu_id, b))) by {
        let choice = step_choice(StepLabel::KillProcessEndpointReleased, u2, n2, cpu_id, b);
        reveal(kernel_u_killed_thread_last_descriptor_released); kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(u2, n2, cpu_id);
        kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b); kill_process_endpoint_released_implies_no_other_holder(u2, n2, choice->Reclaim_0, choice->Reclaim_1);
        reveal(kernel_u_endpoint_released);
    };
}

/// The step of `kill_process_endpoint_released_step_lr` preserves isolation: no thread waits on the released endpoint,
/// whose queue is empty, so no rendezvous peer's channel is gone.
pub proof fn kill_process_endpoint_released_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container),
        kernel_u_killed_thread_last_descriptor_released(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_endpoint_ownership_wf);
    let changed = old_u.thread_map.dom().filter(|t: RwLockThreadPtr| new_u.thread_map[t] != old_u.thread_map[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let thread = old_u.thread_map[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thread_map[t].endpoint_descriptors[j] != thread.endpoint_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies memory_iso(new_u, a, b) by {
            process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
            memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Releasing the PCI functions of the target of a process kill on a cpu of `a`, which lies in `a`, empties the target's array,
/// detaches only functions in that array, none of which a process of `b` holds, and changes root-table owners and the IOTLB, which
/// no domain view contains, so it leaves the view of `b` unchanged.
pub proof fn kill_process_unown_functions_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_unown_functions_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_unown_functions_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_pci_ownership_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target_ptr = kill_process_target(old_u, cpu_id);
    let target = old_u.process_map[target_ptr];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
    assert forall|q: RwLockProcessPtr, bdf: PciBdf| #![trigger old_u.process_map[q].pagetable->Some_0.pci_functions.dom().contains(bdf)]
        old_u.process_map.dom().contains(q) && in_domain(old_u, b, old_u.process_map[q].owning_container) && old_u.process_map[q].pagetable is Some
            && old_u.process_map[q].pagetable->Some_0.pci_functions.dom().contains(bdf)
        implies new_u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] == old_u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] by {
        if target.pagetable->Some_0.pci_functions.dom().contains(bdf) {
            assert(old_u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(target_ptr));
        }
    };
}

/// Releasing the PCI functions of a process kill's target leaves the attach state of every function another process holds.
pub proof fn kill_process_unown_functions_implies_other_functions_attached_unchanged(u: KernelU, n: KernelU, cpu_id: CpuId)
    requires kernel_u_ownership_wf(u), kill_process_middle_step_pre(u, cpu_id), kill_process_unown_functions_step(u, n, cpu_id),
    ensures
        forall|q: RwLockProcessPtr, bdf: PciBdf| #![trigger u.process_map[q].pagetable->Some_0.pci_functions.dom().contains(bdf)]
            u.process_map.dom().contains(q) && q != kill_process_target(u, cpu_id) && u.process_map[q].pagetable is Some && u.process_map[q].pagetable->Some_0.pci_functions.dom().contains(bdf)
            ==> n.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] == u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int],
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_unown_functions_step); reveal(kernel_u_pci_ownership_wf);
    let target_ptr = kill_process_target(u, cpu_id);
    assert forall|q: RwLockProcessPtr, bdf: PciBdf| #![trigger u.process_map[q].pagetable->Some_0.pci_functions.dom().contains(bdf)]
        u.process_map.dom().contains(q) && q != target_ptr && u.process_map[q].pagetable is Some && u.process_map[q].pagetable->Some_0.pci_functions.dom().contains(bdf)
        implies n.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] == u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] by {
        if u.process_map[target_ptr].pagetable->Some_0.pci_functions.dom().contains(bdf) { assert(u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(target_ptr)); }
    };
}

/// Equal views of `b` and the same release of a process kill target's PCI functions, taken by a cpu of `b` in both states, give
/// equal views of `b` afterwards.
pub proof fn kill_process_unown_functions_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_unown_functions_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_unown_functions_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessUnownFunctions, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessUnownFunctions, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessUnownFunctions, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thread->Some_0].syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        DomainView {
            processes: v.processes.insert(prc_ptr, ProcessU {
                pagetable: Some(PageTableU { pci_functions: Map::empty(), ..target.pagetable->Some_0 }),
                iommu_table: match target.iommu_table { Some(t) => Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, ..t }), None => None },
                ..target
            }),
            pci_attached: v.pci_attached.insert(prc_ptr, Map::empty()), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kill_process_unown_functions_step); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        kill_process_unown_functions_implies_other_functions_attached_unchanged(u1, n1, cpu_id);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kill_process_unown_functions_step); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        kill_process_unown_functions_implies_other_functions_attached_unchanged(u2, n2, cpu_id);
    };
}

/// The step of `kill_process_unown_functions_step_lr` preserves isolation: no mapping changes.
pub proof fn kill_process_unown_functions_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_unown_functions_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    assert({
        &&& new_u.process_map.dom() =~= old_u.process_map.dom()
        &&& new_u.container_map == old_u.container_map && new_u.thread_map == old_u.thread_map && new_u.endpoint_map == old_u.endpoint_map
        &&& forall|p: RwLockProcessPtr| #![trigger new_u.process_map[p]] old_u.process_map.dom().contains(p) ==> new_u.process_map[p].owning_container == old_u.process_map[p].owning_container
            && (new_u.process_map[p].pagetable is Some) == (old_u.process_map[p].pagetable is Some)
            && new_u.process_map[p].pagetable->Some_0.mapping_4k == old_u.process_map[p].pagetable->Some_0.mapping_4k
            && new_u.process_map[p].pagetable->Some_0.mapping_2m == old_u.process_map[p].pagetable->Some_0.mapping_2m
            && new_u.process_map[p].pagetable->Some_0.mapping_1g == old_u.process_map[p].pagetable->Some_0.mapping_1g
            && (new_u.process_map[p].iommu_table is Some) == (old_u.process_map[p].iommu_table is Some)
            && new_u.process_map[p].iommu_table->Some_0.mapping_4k == old_u.process_map[p].iommu_table->Some_0.mapping_4k
            && new_u.process_map[p].iommu_table->Some_0.mapping_2m == old_u.process_map[p].iommu_table->Some_0.mapping_2m
            && new_u.process_map[p].iommu_table->Some_0.mapping_1g == old_u.process_map[p].iommu_table->Some_0.mapping_1g
    }) by { reveal(kill_process_middle_step_pre); reveal(kill_process_unown_functions_step); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Locking the page table of the target of a process kill on a cpu of `a`, which lies in `a`, changes only the target and
/// the killer, so it leaves the view of `b` unchanged.
pub proof fn kill_process_lock_table_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_lock_table_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_lock_table_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same lock of a process kill target's page table, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards.
pub proof fn kill_process_lock_table_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_lock_table_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_lock_table_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessLockTable, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessLockTable, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessLockTable, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let killer = v.threads[killer_ptr];
        let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        DomainView {
            processes: v.processes.insert(prc_ptr, ProcessU { pagetable: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..target.pagetable->Some_0 }), ..target }),
            threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Reclaim { flushed: false })), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kill_process_lock_table_step); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kill_process_lock_table_step); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b); };
}

/// The step of `kill_process_lock_table_step_lr` preserves isolation.
pub proof fn kill_process_lock_table_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_lock_table_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_lock_table_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Hiding a root entry of the target's page table on a cpu of `a` drops only mappings and window locks of the target, which
/// lies in `a`, so it leaves the view of `b` unchanged.
pub proof fn kill_process_table_hidden_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_hide_table_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same root-entry hiding of a process kill target's page table, taken by a cpu of `b` in both states
/// and either changing the table in both or in neither, give equal views of `b` afterwards.
pub proof fn kill_process_table_hidden_steps_from_equal_views_and_hiding_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_hide_table_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_hide_table_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessTableHidden, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessTableHidden, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessTableHidden, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thread->Some_0].syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        DomainView {
            processes: if choice->Held_0 { v.processes.insert(prc_ptr, ProcessU { pagetable: Some(kill_process_lowest_l4_hidden(target.pagetable->Some_0)), ..target }) }
                else { v.processes },
            ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillProcessTableHidden, u1, n1, cpu_id, b))) by {
        reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        kill_process_table_hidden_implies_lowest_l4_hidden(u1, n1, kill_process_target(u1, cpu_id));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillProcessTableHidden, u2, n2, cpu_id, b))) by {
        reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        kill_process_table_hidden_implies_lowest_l4_hidden(u2, n2, kill_process_target(u2, cpu_id));
    };
}

/// The step of `kill_process_table_hidden_step_lr` preserves isolation: the target's mappings only shrink.
pub proof fn kill_process_table_hidden_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_hide_table_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// A process kill TLB flush changes only cpu TLBs, which no domain view contains.
pub proof fn kill_process_tlb_cleared_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_flush_step_pre(old_u, cpu_id),
        kernel_u_cpu_tlb_pcid_flushed(old_u, new_u, old_u.process_map[kill_process_target(old_u, cpu_id)].pcid, None),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_cpu_tlb_pcid_flushed); }

/// Equal views of `b` and the same process kill TLB flush, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn kill_process_tlb_cleared_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_flush_step_pre(u1, cpu_id),
        kernel_u_cpu_tlb_pcid_flushed(u1, n1, u1.process_map[kill_process_target(u1, cpu_id)].pcid, None), kill_process_tlb_flushed_cpus_in_step_or_running(u1, n1, kill_process_target(u1, cpu_id)),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_flush_step_pre(u2, cpu_id),
        kernel_u_cpu_tlb_pcid_flushed(u2, n2, u2.process_map[kill_process_target(u2, cpu_id)].pcid, None), kill_process_tlb_flushed_cpus_in_step_or_running(u2, n2, kill_process_target(u2, cpu_id)),
        step_choice(StepLabel::KillProcessTlbCleared, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessTlbCleared, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessTlbCleared, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(n1, b) =~~= domain_view(u1, b)) by { reveal(kernel_u_cpu_tlb_pcid_flushed); };
    assert(domain_view(n2, b) =~~= domain_view(u2, b)) by { reveal(kernel_u_cpu_tlb_pcid_flushed); };
}

/// The step of `kill_process_tlb_cleared_step_lr` preserves isolation.
pub proof fn kill_process_tlb_cleared_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_flush_step_pre(old_u, cpu_id),
        kernel_u_cpu_tlb_pcid_flushed(old_u, new_u, old_u.process_map[kill_process_target(old_u, cpu_id)].pcid, None),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_cpu_tlb_pcid_flushed);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Recording the flush of a process kill on a cpu of `a` changes only the killer, a thread of `a`.
pub proof fn kill_process_flushed_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_flush_step_pre(old_u, cpu_id),
        kill_process_record_flush_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kill_process_middle_step_pre); reveal(kill_process_record_flush_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same record of a process kill's flush, taken by a cpu of `b` in both states, give equal views of
/// `b` afterwards.
pub proof fn kill_process_flushed_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_flush_step_pre(u1, cpu_id), kill_process_record_flush_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_flush_step_pre(u2, cpu_id), kill_process_record_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessFlushed, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessFlushed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessFlushed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let killer = v.threads[killer_ptr];
        let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
        DomainView { threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Reclaim { flushed: true })), ..v }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kill_process_record_flush_step); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kill_process_record_flush_step); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b); };
}

/// The step of `kill_process_flushed_step_lr` preserves isolation.
pub proof fn kill_process_flushed_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_flush_step_pre(old_u, cpu_id),
        kill_process_record_flush_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_record_flush_step); assert(old_u.thread_map.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A process kill IOMMU leaf step on a cpu of `a` removes one IOMMU mapping of the target, which lies in `a`, so it
/// leaves the view of `b` unchanged.
pub proof fn kill_process_iommu_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_iommu_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_iommu_leaf_step);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same process kill IOMMU leaf step, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards: the step removes the least mapped IOVA of the target, which lies in `b`.
pub proof fn kill_process_iommu_leaf_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_iommu_leaf_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_iommu_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessIommuLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessIommuLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessIommuLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thread->Some_0].syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        let iommu_table = target.iommu_table->Some_0;
        DomainView {
            processes: v.processes.insert(prc_ptr, ProcessU {
                iommu_table: Some(PageTableU { mapping_4k: iommu_table.mapping_4k.remove(kill_process_least_usize(iommu_table.mapping_4k.dom())), ..iommu_table }), ..target
            }),
            ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kill_process_iommu_leaf_step); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        kill_process_iommu_leaf_removed_implies_least_iova_removed(u1, n1, kill_process_target(u1, cpu_id));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kill_process_iommu_leaf_step); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        kill_process_iommu_leaf_removed_implies_least_iova_removed(u2, n2, kill_process_target(u2, cpu_id));
    };
}

/// The step of `kill_process_iommu_leaf_step_lr` preserves isolation: the target's IOMMU mappings only shrink, and they are
/// empty when the target lies in either domain.
pub proof fn kill_process_iommu_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_iommu_leaf_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_iommu_leaf_step);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Refunding 4K, 2M, or 1G quota of a process kill on a cpu of `a` raises the quota of the container of the target, which lies in `a`,
/// or of an ancestor of it, neither of which lies in `b`.
pub proof fn kill_process_refund_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_refund_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_container_tree_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let container = old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same process kill refund, taken by a cpu of `b` in both states and leaving the same quotas to the
/// containers of `b`, give equal views of `b` afterwards.
pub proof fn kill_process_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_refund_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_refund_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessRefund, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessRefund, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessRefund, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| DomainView {
        containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
            quota_4k: choice->Quotas_0[c].0, quota_2m: choice->Quotas_0[c].1, quota_1g: choice->Quotas_0[c].2, ..v.containers[c]
        }),
        ..v
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillProcessRefund, u1, n1, cpu_id, b))) by {
        reveal(kill_process_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillProcessRefund, u2, n2, cpu_id, b))) by {
        reveal(kill_process_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
    };
}

/// The step of `kill_process_refund_step_lr` preserves isolation: it changes only container quotas.
pub proof fn kill_process_refund_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_refund_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Returning one size of the quota of the target of a process kill on a cpu of `a`, which lies in `a`, to its container
/// changes only the target, its container, and the killer, so it leaves the view of `b` unchanged.
pub proof fn kill_process_quota_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_return_quota_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_return_quota_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let container = old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[container].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a process kill on a cpu of `b` returns one size of its target's quota, from its view `v` before.
#[verifier::opaque]
pub open spec fn kill_process_quota_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
    let killer = v.threads[killer_ptr];
    let (prc_ptr, stage) = kill_process_record_of(killer.syscall_progress->Some_0);
    let target = v.processes[prc_ptr];
    let container = v.containers[target.owning_container];
    let size = kill_process_quota_stage_after(stage)->Some_0->Quota_returned;
    DomainView {
        containers: v.containers.insert(target.owning_container, match size {
            PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + target.quota_4k) as usize, ..container },
            PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + target.quota_2m) as usize, ..container },
            PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + target.quota_1g) as usize, ..container },
        }),
        processes: v.processes.insert(prc_ptr, match size {
            PageSize::SZ4k => ProcessU { quota_4k: 0, ..target }, PageSize::SZ2m => ProcessU { quota_2m: 0, ..target }, PageSize::SZ1g => ProcessU { quota_1g: 0, ..target },
        }),
        threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Quota { returned: size })), ..v
    }
}

/// The view of `b` after a process kill on a cpu of `b` returns one size of its target's quota is `kill_process_quota_post_view` of
/// its view before.
pub proof fn kill_process_quota_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_return_quota_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_quota_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_quota_post_view(domain_view(u, b), cpu_id)) by {
        reveal(kill_process_quota_post_view); reveal(kill_process_return_quota_step); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    };
}

/// Equal views of `b` and the same return of one size of a process kill target's quota, taken by a cpu of `b` in both states,
/// give equal views of `b` afterwards.
pub proof fn kill_process_quota_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_return_quota_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_return_quota_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessQuota, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessQuota, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessQuota, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_quota_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_quota_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `kill_process_quota_step_lr` preserves isolation.
pub proof fn kill_process_quota_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_return_quota_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_return_quota_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Unlocking the reclaimed tables of the target of a process kill on a cpu of `a`, which lies in `a`, changes only the
/// target and the killer, so it leaves the view of `b` unchanged.
pub proof fn kill_process_unlock_table_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_unlock_table_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_unlock_table_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let target = old_u.process_map[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[target.owning_container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same unlock of a process kill target's tables, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards.
pub proof fn kill_process_unlock_table_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_unlock_table_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_unlock_table_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessUnlockTable, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessUnlockTable, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessUnlockTable, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let killer = v.threads[killer_ptr];
        let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        DomainView {
            processes: v.processes.insert(prc_ptr, ProcessU {
                pagetable: Some(PageTableU { lock_state: LockStateU::Unlocked, ..target.pagetable->Some_0 }),
                iommu_table: match target.iommu_table { Some(t) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..t }), None => None }, ..target
            }),
            threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::TablesEmptied)), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kill_process_unlock_table_step); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kill_process_unlock_table_step); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b); };
}

/// The step of `kill_process_unlock_table_step_lr` preserves isolation.
pub proof fn kill_process_unlock_table_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_unlock_table_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_unlock_table_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Making the target of a process kill on a cpu of `a`, which lies in `a`, a zombie changes only the target, its
/// container, and the killer, so it leaves the view of `b` unchanged.
pub proof fn kill_process_zombify_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_zombify_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_zombify_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let container = old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same zombification of a process kill's target, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards.
pub proof fn kill_process_zombify_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_zombify_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_zombify_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessZombify, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessZombify, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessZombify, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let killer = v.threads[killer_ptr];
        let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        let container = v.containers[target.owning_container];
        DomainView {
            containers: v.containers.insert(target.owning_container, ContainerU { free_pcids: container.free_pcids.insert(target.pcid), ..container }),
            processes: v.processes.insert(prc_ptr, ProcessU { zombie: true, pagetable: None, iommu_table: None, ..target }),
            pci_attached: v.pci_attached.insert(prc_ptr, Map::empty()),
            threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Retire)), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kill_process_zombify_step); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kill_process_zombify_step); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b); };
}

/// The step of `kill_process_zombify_step_lr` preserves isolation: the target's tables are hidden.
pub proof fn kill_process_zombify_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_zombify_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_zombify_step); assert(old_u.thread_map.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Moving an already zombie target of a process kill on a cpu of `a` to retiring changes only the killer, a thread of
/// `a`.
pub proof fn kill_process_zombie_retire_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_start_retire_zombie_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kill_process_middle_step_pre); reveal(kill_process_start_retire_zombie_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same move of a zombie process kill target to retiring, taken by a cpu of `b` in both states, give
/// equal views of `b` afterwards.
pub proof fn kill_process_zombie_retire_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_start_retire_zombie_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_start_retire_zombie_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessZombieRetire, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessZombieRetire, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessZombieRetire, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let killer = v.threads[killer_ptr];
        DomainView { threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, kill_process_record_of(killer.syscall_progress->Some_0).0, KillStage::Retire)), ..v }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kill_process_start_retire_zombie_step); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kill_process_start_retire_zombie_step); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b); };
}

/// The step of `kill_process_zombie_retire_step_lr` preserves isolation.
pub proof fn kill_process_zombie_retire_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_start_retire_zombie_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_start_retire_zombie_step); assert(old_u.thread_map.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Retiring the empty zombie target of a process kill on a cpu of `a`, which lies in `a`, removes it from its ancestors,
/// which share its container, and from its container, so it leaves the view of `b` unchanged.
pub proof fn kill_process_retire_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_retire_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_retire_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_ownership_wf);
    let owner = old_u.cpu_array[cpu_id as int].owning_container;
    let container = old_u.process_map[kill_process_target(old_u, cpu_id)].owning_container;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf);
        if container != owner {
            if owner != a { assert(old_u.container_map[owner].uppertree_seq.contains(a)); }
            assert(old_u.container_map[container].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same retirement of a process kill's target, taken by a cpu of `b` in both states and leaving the
/// same quotas to the containers of `b`, give equal views of `b` afterwards.
pub proof fn kill_process_retire_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_retire_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_retire_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessRetire, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessRetire, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessRetire, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
        let killer = v.threads[killer_ptr];
        let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        let parent_ptr = target.parent->Some_0;
        let container = v.containers[target.owning_container];
        DomainView {
            containers: v.containers.insert(target.owning_container, ContainerU {
                owned_processes: container.owned_processes.remove(prc_ptr), quota_4k: choice->Quotas_0[target.owning_container].0, ..container
            }),
            processes: Map::new(v.processes.dom().remove(prc_ptr), |p: RwLockProcessPtr| if target.uppertree_seq.contains(p) {
                ProcessU {
                    children: if p == parent_ptr { v.processes[p].children.remove_value(prc_ptr) } else { v.processes[p].children },
                    subtree_set: v.processes[p].subtree_set.remove(prc_ptr), ..v.processes[p]
                }
            } else { v.processes[p] }),
            pci_attached: v.pci_attached.remove(prc_ptr),
            threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, parent_ptr, KillStage::Walk)), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillProcessRetire, u1, n1, cpu_id, b))) by {
        reveal(kill_process_retire_step); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillProcessRetire, u2, n2, cpu_id, b))) by {
        reveal(kill_process_retire_step); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
    };
}

/// The step of `kill_process_retire_step_lr` preserves isolation.
pub proof fn kill_process_retire_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_retire_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    assert(old_u.thread_map.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
    reveal(kill_process_retire_step);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Finishing a process kill on a cpu of `a` unlocks the cpu and its running process and thread, all of `a`, so it leaves
/// the view of `b` unchanged.
pub proof fn kill_process_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_exit_step_pre(old_u, cpu_id),
        kill_process_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same process kill finish, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn kill_process_finish_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_exit_step_pre(u1, cpu_id), kill_process_exit_step(u1, n1, cpu_id),
        kill_process_exit_step_pre(u2, cpu_id), kill_process_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let prc_ptr = cpu.current_process->Some_0;
        let thrd_ptr = cpu.current_thread->Some_0;
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..v.processes[prc_ptr] }),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..v.threads[thrd_ptr] }), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `kill_process_finish_step_lr` preserves isolation.
pub proof fn kill_process_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_exit_step_pre(old_u, cpu_id),
        kill_process_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The process kill result of a cpu of `b` reads only the view of `b`: the cpu, its running process and thread, and the
/// child process at `child_index`, which shares the running process's container.
pub proof fn kill_process_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, child_index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures kill_process_syscall_result(u1, cpu_id, child_index) == kill_process_syscall_result(u2, cpu_id, child_index),
{
    let cpu = u1.cpu_array[cpu_id as int];
    let process = u1.process_map[cpu.current_process->Some_0];
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& cpu.state is Running ==> v1.processes.dom().contains(cpu.current_process->Some_0) && v1.processes[cpu.current_process->Some_0] == v2.processes[cpu.current_process->Some_0]
        &&& cpu.state is Running ==> v1.threads.dom().contains(cpu.current_thread->Some_0) && v1.threads[cpu.current_thread->Some_0] == v2.threads[cpu.current_thread->Some_0]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
    if cpu.state is Running && child_index < process.children.len() {
        let child = process.children[child_index as int];
        assert(domain_view(u1, b).processes.dom().contains(child)) by {
            reveal(kernel_u_process_children_wf);
            assert(process.children.contains(child));
        };
        assert(domain_view(u1, b).processes[child] == domain_view(u2, b).processes[child]);
    }
}
} // verus!
