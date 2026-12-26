use vstd::prelude::*;
use crate::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use crate::ni_thread_exit::thread_exit_holders_shrunk_implies_isolated_preserved;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn kill_process_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let target = kill_process_target(old_u, cpu_id);
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    let thrd_ptr = kill_process_least_usize(changed);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[thrd_ptr].edp_descriptors[j] != old_u.thrd_mp[thrd_ptr].edp_descriptors[j]);
    let woken = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].state is WAITING_REPLY && new_u.thrd_mp[t].state is SCHEDULED);
    let in_b = new_u.ctn_mp.dom().filter(|c: RwLockContainerPtr| in_domain(new_u, b, c));
    let quotas = Map::new(in_b, |c: RwLockContainerPtr| (new_u.ctn_mp[c].quota_4k, new_u.ctn_mp[c].quota_2m, new_u.ctn_mp[c].quota_1g));
    let killer_prc_ptr = old_u.cpu_arr[cpu_id as int].current_prc->Some_0;
    match label {
        StepLabel::KillProcessDescriptorDropped | StepLabel::KillProcessEndpointReleased | StepLabel::KillProcessEndpointReleasedToKiller
            | StepLabel::KillProcessWaitingDescriptorDropped | StepLabel::KillProcessWaitingEndpointReleased | StepLabel::KillProcessWaitingEndpointReleasedToKiller =>
            StepChoice::Reclaim(thrd_ptr, kill_process_least_from(dropped.to_iset(), 0, MAX_NUM_ENDPOINT_DESCRIPTORS as int)),
        StepLabel::KillProcessCallerWoken => StepChoice::Reclaim(old_u.thrd_mp[kill_process_least_usize(woken)].callee->Some_0, 0),
        StepLabel::KillProcessDeadCallerLocked => StepChoice::Reclaim(kill_process_least_usize(old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].lock_state is Unlocked
            && new_u.thrd_mp.dom().contains(t) && new_u.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: cpu_id }))), 0),
        StepLabel::KillProcessDeadCallerFreed => StepChoice::Reclaim(kill_process_least_usize(old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom())), 0),
        StepLabel::KillProcessDanglingReclaimed | StepLabel::KillProcessDanglingReclaimedToKiller => StepChoice::Reclaim(kill_process_least_usize(old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom())), 0),
        StepLabel::KillProcessTableHidden => StepChoice::Held(new_u.prc_mp[target].pt != old_u.prc_mp[target].pt),
        StepLabel::KillProcessRefund | StepLabel::KillProcessRetire => StepChoice::KillQuotas(quotas, (new_u.prc_mp[killer_prc_ptr].quota_4k, new_u.prc_mp[killer_prc_ptr].quota_2m, new_u.prc_mp[killer_prc_ptr].quota_1g)),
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
        pt_window_locks: t.pt_window_locks.restrict(t.pt_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) as int != l)),
        ..t
    }
}

/// The marked process and stage that the killer's progress `progress` records (`kill_process_target_and_stage`).
pub open spec fn kill_process_record_of(progress: SyscallProgress) -> (RwLockProcessPtr, KillStage) {
    match progress {
        SyscallProgress::KillProcess { prc_ptr: process, stage } => (process, stage),
        SyscallProgress::KillContainer { stage: ContainerKillStage::Process { prc_ptr: process, stage }, .. } => (process, stage),
        _ => arbitrary(),
    }
}

/// The killer `killer` moved to `process` at `stage` (`kill_process_killer_at`).
pub open spec fn kill_process_killer_moved(killer: ThreadU, process: RwLockProcessPtr, stage: KillStage) -> ThreadU {
    ThreadU {
        syscall_progress: match killer.syscall_progress->Some_0 {
            SyscallProgress::KillContainer { ctn_ptr: container, .. } => Some(SyscallProgress::KillContainer { ctn_ptr: container, stage: ContainerKillStage::Process { prc_ptr: process, stage } }),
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
    requires u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
    ensures u2.ctn_mp.dom().contains(b), steps_in_domain(u2, cpu_id, b), u2.cpu_arr[cpu_id as int] == u1.cpu_arr[cpu_id as int],
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b));
}

/// The killer and the target of a process kill on a cpu of `b` lie in `b`.
pub proof fn kill_process_step_pre_implies_killer_and_target_in_domain(u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b), kill_process_middle_step_pre(u, cpu_id),
    ensures
        u.thrd_mp.dom().contains(kill_killer(u, cpu_id)), in_domain(u, b, u.thrd_mp[kill_killer(u, cpu_id)].owning_ctn),
        u.prc_mp.dom().contains(kill_process_target(u, cpu_id)), in_domain(u, b, u.prc_mp[kill_process_target(u, cpu_id)].owning_ctn),
        u.ctn_mp.dom().contains(u.prc_mp[kill_process_target(u, cpu_id)].owning_ctn),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_ownership_wf);
    let owner = u.cpu_arr[cpu_id as int].owning_ctn;
    let container = u.prc_mp[kill_process_target(u, cpu_id)].owning_ctn;
    assert(in_domain(u, b, container)) by {
        reveal(kernel_u_container_tree_wf);
        if container != owner {
            if owner != b { assert(u.ctn_mp[owner].uppertree_seq.contains(b)); }
            assert(u.ctn_mp[container].uppertree_seq.contains(b));
        }
    };
}

/// A killed-thread descriptor release takes the least thread it changes and the least descriptor of it that it drops.
pub proof fn kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(u: KernelU, n: KernelU, cpu_id: CpuId)
    requires
        kernel_u_killed_thread_descriptor_dropped(u, n, cpu_id) || kernel_u_killed_thread_last_descriptor_released(u, n, cpu_id)
            || kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, n, cpu_id),
    ensures ({
        let changed = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| n.thrd_mp[t] != u.thrd_mp[t]);
        let thrd_ptr = kill_process_least_usize(changed);
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| n.thrd_mp[thrd_ptr].edp_descriptors[j] != u.thrd_mp[thrd_ptr].edp_descriptors[j]);
        let index = kill_process_least_from(dropped.to_iset(), 0, MAX_NUM_ENDPOINT_DESCRIPTORS as int);
        &&& changed.contains(thrd_ptr)
        &&& dropped.contains(index)
        &&& index < u.thrd_mp[thrd_ptr].edp_descriptors.len()
    }),
{
    reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_killed_thread_last_descriptor_released);
    reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process);
    let changed = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| n.thrd_mp[t] != u.thrd_mp[t]);
    kill_process_nonempty_implies_least_usize_member(changed);
    let thrd_ptr = kill_process_least_usize(changed);
    let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| n.thrd_mp[thrd_ptr].edp_descriptors[j] != u.thrd_mp[thrd_ptr].edp_descriptors[j]);
    kill_process_nonempty_implies_least_from_member(dropped, MAX_NUM_ENDPOINT_DESCRIPTORS as int);
    let index = kill_process_least_from(dropped.to_iset(), 0, MAX_NUM_ENDPOINT_DESCRIPTORS as int);
    let descriptors = u.thrd_mp[thrd_ptr].edp_descriptors;
    if index >= descriptors.len() { assert(descriptors.update(index, None) =~= descriptors); }
}

/// A table-hidden step that changes the page table of `prc_ptr` drops exactly its keys under the lowest L4 index.
pub proof fn kill_process_table_hidden_implies_lowest_l4_hidden(u: KernelU, n: KernelU, prc_ptr: RwLockProcessPtr)
    requires process_pagetable_lowest_l4_hidden(u, n, prc_ptr),
    ensures
        n.prc_mp[prc_ptr].pt != u.prc_mp[prc_ptr].pt
            ==> n.prc_mp[prc_ptr].pt == Some(kill_process_lowest_l4_hidden(u.prc_mp[prc_ptr].pt->Some_0)),
{
    reveal(process_pagetable_lowest_l4_hidden);
    let o = u.prc_mp[prc_ptr].pt->Some_0;
    let t = n.prc_mp[prc_ptr].pt->Some_0;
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
        assert(o.pt_window_locks.restrict(t.pt_window_locks.dom()) =~= o.pt_window_locks) by {
            assert forall|w: WindowVa| #![trigger o.pt_window_locks.dom().contains(w)] o.pt_window_locks.dom().contains(w) implies t.pt_window_locks.dom().contains(w) by {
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
        assert(t.pt_window_locks.dom() =~= o.pt_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) as int != l)) by {
            assert forall|w: WindowVa| #![trigger o.pt_window_locks.dom().contains(w)] o.pt_window_locks.dom().contains(w)
                implies (t.pt_window_locks.dom().contains(w) <==> spec_v2l4index(w.va) as int != l) by {
                assert(w == WindowVa { va: w.va }); assert(pagetable_key_dropped(o, t, w.va) || pagetable_has_key(t, w.va));
            };
        };
    }
}

/// An IOMMU leaf step of `prc_ptr` removes the least mapped IOVA of its IOMMU table.
pub proof fn kill_process_iommu_leaf_removed_implies_least_iova_removed(u: KernelU, n: KernelU, prc_ptr: RwLockProcessPtr)
    requires kernel_u_process_iommu_leaf_removed(u, n, prc_ptr),
    ensures ({
        let iommu_table = u.prc_mp[prc_ptr].it->Some_0;
        let m = iommu_table.mapping_4k;
        n.prc_mp[prc_ptr] == (ProcessU { it: Some(PageTableU { mapping_4k: m.remove(kill_process_least_usize(m.dom())), ..iommu_table }), ..u.prc_mp[prc_ptr] })
    }),
{
    reveal(kernel_u_process_iommu_leaf_removed);
    let iommu_table = u.prc_mp[prc_ptr].it->Some_0;
    let m = iommu_table.mapping_4k;
    let kept = n.prc_mp[prc_ptr].it->Some_0.mapping_4k.dom();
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
    let process = old_u.prc_mp[old_u.cpu_arr[cpu_id as int].current_prc->Some_0];
    assert(process.children.contains(process.children[child_index as int]));
}

/// Equal views of `b` and the same process kill entry, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn kill_process_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    child_index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_enter_step_pre(u1, cpu_id, child_index), kill_process_enter_step(u1, n1, cpu_id, child_index),
        kill_process_enter_step_pre(u2, cpu_id, child_index), kill_process_enter_step(u2, n2, cpu_id, child_index),
        step_choice(StepLabel::KillProcessEnter { child_index }, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessEnter { child_index }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessEnter { child_index }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let prc_ptr = cpu.current_prc->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let child_ptr = v.processes[prc_ptr].children[child_index as int];
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu })),
            processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..v.processes[prc_ptr] })
                .insert(child_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..v.processes[child_ptr] }),
            threads: v.threads.insert(thrd_ptr, ThreadU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: kill_process_progress(child_ptr, KillStage::Walk), ..v.threads[thrd_ptr]
            }),
            ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        let process = u1.prc_mp[u1.cpu_arr[cpu_id as int].current_prc->Some_0];
        reveal(kill_process_enter_step_pre); reveal(kill_process_enter_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_children_wf);
        assert(process.children.contains(process.children[child_index as int]));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        let process = u2.prc_mp[u2.cpu_arr[cpu_id as int].current_prc->Some_0];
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
        &&& new_u.prc_mp.dom() =~= old_u.prc_mp.dom() && new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom()
        &&& new_u.ctn_mp == old_u.ctn_mp && new_u.edp_mp == old_u.edp_mp
        &&& forall|p: RwLockProcessPtr| #![trigger new_u.prc_mp[p]] new_u.prc_mp[p].owning_ctn == old_u.prc_mp[p].owning_ctn
            && new_u.prc_mp[p].pt == old_u.prc_mp[p].pt && new_u.prc_mp[p].it == old_u.prc_mp[p].it
        &&& forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn
            && new_u.thrd_mp[t].state == old_u.thrd_mp[t].state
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
    assert(target.children.contains(target.children[0]));
}

/// The view of `b` after a `kill_process_mark_child` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_mark_child_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let killer = v.threads[killer_ptr];
    let child_ptr = v.processes[kill_process_record_of(killer.syscall_progress->Some_0).0].children[0];
    DomainView {
        processes: v.processes.insert(child_ptr, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..v.processes[child_ptr] }),
        threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, child_ptr, KillStage::Walk)), ..v
    }
}

/// The view of `b` after a `kill_process_mark_child` step on a cpu of `b` is `kill_process_mark_child_post_view` of its view before.
pub proof fn kill_process_mark_child_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_mark_child_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_mark_child_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_mark_child_post_view(domain_view(u, b), cpu_id)) by {
        reveal(kill_process_mark_child_post_view); let target = u.prc_mp[kill_process_target(u, cpu_id)];
        reveal(kill_process_mark_child_step); reveal(kernel_u_process_children_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
        assert(target.children.contains(target.children[0]));
    };
}

/// Equal views of `b` and the same descent of a process kill into a child, taken by a cpu of `b` in both states, give equal views
/// of `b` afterwards.
pub proof fn kill_process_mark_child_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_mark_child_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_mark_child_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessMarkChild, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessMarkChild, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessMarkChild, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_mark_child_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_mark_child_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
    reveal(kill_process_mark_child_step); assert(old_u.thrd_mp.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
    assert(target.owned_thrds.contains(target.owned_thrds[0]));
}

/// The view of `b` after a `kill_process_dangling` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_dangling_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).0;
    let target = v.processes[prc_ptr];
    let victim_ptr = target.owned_thrds[0];
    let victim = v.threads[victim_ptr];
    DomainView {
        processes: v.processes.insert(prc_ptr, kill_process_absorb_thread(target, victim_ptr, victim)),
        threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim }), ..v
    }
}

/// The view of `b` after a `kill_process_dangling` step on a cpu of `b` is `kill_process_dangling_post_view` of its view before.
pub proof fn kill_process_dangling_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_make_dangling_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_dangling_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_dangling_post_view(domain_view(u, b), cpu_id)) by {
        reveal(kill_process_dangling_post_view); let target = u.prc_mp[kill_process_target(u, cpu_id)];
        reveal(kill_process_make_dangling_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
        assert(target.owned_thrds.contains(target.owned_thrds[0]));
    };
}

/// Equal views of `b` and the same turn of a thread of a process kill's target into a dangling thread, taken by a cpu of `b` in
/// both states, give equal views of `b` afterwards.
pub proof fn kill_process_dangling_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_make_dangling_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_make_dangling_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDangling, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDangling, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDangling, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_dangling_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_dangling_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
    assert(target.owned_thrds.contains(target.owned_thrds[0]));
}

/// Equal views of `b` and the same marking of a thread of a process kill's target, taken by a cpu of `b` in both states, give
/// equal views of `b` afterwards.
pub proof fn kill_process_mark_thread_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_mark_thread_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_mark_thread_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessMarkThread, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessMarkThread, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessMarkThread, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let killer = v.threads[killer_ptr];
        let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
        let victim_ptr = v.processes[prc_ptr].owned_thrds[0];
        DomainView {
            threads: v.threads.insert(victim_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..v.threads[victim_ptr] })
                .insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Thread { thrd_ptr: victim_ptr })), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        let target = u1.prc_mp[kill_process_target(u1, cpu_id)];
        reveal(kill_process_mark_thread_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        assert(target.owned_thrds.contains(target.owned_thrds[0]));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        let target = u2.prc_mp[kill_process_target(u2, cpu_id)];
        reveal(kill_process_mark_thread_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        assert(target.owned_thrds.contains(target.owned_thrds[0]));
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
    reveal(kill_process_mark_thread_step); assert(old_u.thrd_mp.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a `kill_process_dequeue_scheduled` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_dequeue_scheduled_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let victim_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).1->Thread_thrd_ptr;
    let victim = v.threads[victim_ptr];
    let shard = victim.state->SCHEDULED_cpu_id;
    let container = v.containers[victim.owning_ctn];
    DomainView {
        containers: v.containers.insert(victim.owning_ctn, ContainerU {
            run_queues: container.run_queues.update(shard as int, container.run_queues[shard as int].remove_value(victim_ptr)), ..container
        }),
        threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, pending_ret: None, fp: None, ..victim }), ..v
    }
}

/// The view of `b` after a `kill_process_dequeue_scheduled` step on a cpu of `b` is `kill_process_dequeue_scheduled_post_view` of its view before.
pub proof fn kill_process_dequeue_scheduled_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_kill_scheduled_victim_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_dequeue_scheduled_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_dequeue_scheduled_post_view(domain_view(u, b), cpu_id)) by { reveal(kill_process_dequeue_scheduled_post_view); reveal(kill_process_kill_scheduled_victim_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); };
}

/// Equal views of `b` and the same dequeue of a process kill's victim from a scheduler shard, taken by a cpu of `b` in both
/// states, give equal views of `b` afterwards.
pub proof fn kill_process_dequeue_scheduled_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_kill_scheduled_victim_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_kill_scheduled_victim_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDequeueScheduled, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDequeueScheduled, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDequeueScheduled, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_dequeue_scheduled_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_dequeue_scheduled_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    let victim_ptr = kill_process_stage(old_u, cpu_id)->Thread_thrd_ptr;
    let ep_ptr = old_u.thrd_mp[victim_ptr].blocking_edp_ptr->Some_0;
    let endpoint = old_u.edp_mp[ep_ptr];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
    assert(old_u.thrd_mp[victim_ptr].owning_ctn == target.owning_ctn);
    assert(endpoint.queue.contains(victim_ptr));
    endpoint.queue.index_of_first_ensures(victim_ptr);
    let j = endpoint.queue.index_of_first(victim_ptr)->Some_0;
    assert forall|h: (RwLockThreadPtr, EndpointIdx)| #![trigger endpoint.owning_thrds.contains(h)] endpoint.owning_thrds.contains(h)
        implies !in_domain(old_u, b, endpoint.owning_ctn) by {
        let holder = old_u.thrd_mp[h.0].owning_ctn;
        assert(h == (h.0, h.1));
        assert(endpoint.queue[j] == victim_ptr);
        assert(old_u.thrd_mp[h.0].edp_descriptors[h.1 as int] == Some(ep_ptr));
        assert(!in_domain(old_u, b, holder));
        if in_domain(old_u, b, endpoint.owning_ctn) && endpoint.owning_ctn != holder && endpoint.owning_ctn != b {
            reveal(kernel_u_container_tree_wf);
            assert(old_u.ctn_mp[endpoint.owning_ctn].uppertree_seq.contains(b));
            assert(old_u.ctn_mp[holder].uppertree_seq.contains(endpoint.owning_ctn));
            assert(old_u.ctn_mp[holder].uppertree_seq.contains(b));
        }
    };
    if in_domain(old_u, b, endpoint.owning_ctn) { assert(endpoint.owning_thrds =~= Set::<(RwLockThreadPtr, EndpointIdx)>::empty()); }
    assert forall|t: RwLockThreadPtr, i: int| #![trigger old_u.thrd_mp[t].edp_descriptors[i]]
        old_u.thrd_mp.dom().contains(t) && in_domain(old_u, b, old_u.thrd_mp[t].owning_ctn) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
        implies old_u.thrd_mp[t].edp_descriptors[i] != Some(ep_ptr) by {
        if old_u.thrd_mp[t].edp_descriptors[i] == Some(ep_ptr) {
            assert(endpoint.owning_thrds.contains((t, i as EndpointIdx)));
            assert(endpoint.queue[j] == victim_ptr);
        }
    };
}

/// The view of `b` after a `kill_process_dequeue_endpoint` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_dequeue_endpoint_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let victim_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).1->Thread_thrd_ptr;
    let victim = v.threads[victim_ptr];
    let ep_ptr = victim.blocking_edp_ptr->Some_0;
    DomainView {
        threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, blocking_edp_ptr: None, fp: None, ..victim }),
        endpoints: if v.endpoints.dom().contains(ep_ptr) {
            v.endpoints.insert(ep_ptr, EndpointU { queue: v.endpoints[ep_ptr].queue.remove_value(victim_ptr), ..v.endpoints[ep_ptr] })
        } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
            if v.threads[t].edp_descriptors[i] == Some(ep_ptr) {
                Some(EndpointU { queue: v.held_endpoints[t][i]->Some_0.queue.remove_value(victim_ptr), ..v.held_endpoints[t][i]->Some_0 })
            } else { v.held_endpoints[t][i] })),
        ..v
    }
}

/// The view of `b` after a `kill_process_dequeue_endpoint` step on a cpu of `b` is `kill_process_dequeue_endpoint_post_view` of its view before.
pub proof fn kill_process_dequeue_endpoint_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_kill_waiting_victim_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_dequeue_endpoint_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_dequeue_endpoint_post_view(domain_view(u, b), cpu_id)) by { reveal(kill_process_dequeue_endpoint_post_view); reveal(kill_process_kill_waiting_victim_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); };
}

/// Equal views of `b` and the same dequeue of a process kill's victim from an endpoint queue, taken by a cpu of `b` in both
/// states, give equal views of `b` afterwards. The endpoint may lie outside `b`; the view holds it wherever a thread of `b` holds it.
pub proof fn kill_process_dequeue_endpoint_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_kill_waiting_victim_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_kill_waiting_victim_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDequeueEndpoint, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDequeueEndpoint, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDequeueEndpoint, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_dequeue_endpoint_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_dequeue_endpoint_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
    let victim_ptr = kill_process_stage(old_u, cpu_id)->Thread_thrd_ptr;
    let ep_ptr = old_u.thrd_mp[victim_ptr].blocking_edp_ptr->Some_0;
    let queue = old_u.edp_mp[ep_ptr].queue;
    queue.index_of_first_ensures(victim_ptr);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Write-locking and marking the cpu running the marked victim of a process kill on a cpu of `a` changes only that cpu, which
/// shares the victim's container, a container of `a`, so it leaves the view of `b` unchanged.
pub proof fn kill_process_mark_cpu_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_mark_running_victim_cpu_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_mark_running_victim_cpu_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_running_thread_cpu_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a `kill_process_mark_cpu` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_mark_cpu_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let victim_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).1->Thread_thrd_ptr;
    let remote = v.threads[victim_ptr].state->RUNNING_cpu_id;
    DomainView {
        cpus: v.cpus.update(remote as int, Some(CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..v.cpus[remote as int]->Some_0 })),
        ..v
    }
}

/// The view of `b` after a `kill_process_mark_cpu` step on a cpu of `b` is `kill_process_mark_cpu_post_view` of its view before.
pub proof fn kill_process_mark_cpu_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_mark_running_victim_cpu_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_mark_cpu_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_mark_cpu_post_view(domain_view(u, b), cpu_id)) by {
        reveal(kill_process_mark_cpu_post_view); reveal(kill_process_mark_running_victim_cpu_step);
        reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_running_thread_cpu_wf);
        kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    };
}

/// Equal views of `b` and the same marking of the cpu running a process kill's victim, taken by a cpu of `b` in both states,
/// give equal views of `b` afterwards.
pub proof fn kill_process_mark_cpu_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_mark_running_victim_cpu_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_mark_running_victim_cpu_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessMarkCpu, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessMarkCpu, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessMarkCpu, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_mark_cpu_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_mark_cpu_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `kill_process_mark_cpu_step_lr` preserves isolation.
pub proof fn kill_process_mark_cpu_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_mark_running_victim_cpu_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_process_mark_running_victim_cpu_step);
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a `kill_process_cpu_to_idle` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_cpu_to_idle_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let victim_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).1->Thread_thrd_ptr;
    let victim = v.threads[victim_ptr];
    let remote = victim.state->RUNNING_cpu_id;
    DomainView {
        cpus: v.cpus.update(remote as int, Some(CpuU {
            lock_state: LockStateU::Unlocked, being_killed: false, state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None,
            ..v.cpus[remote as int]->Some_0
        })),
        threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, fp: None, ..victim }), ..v
    }
}

/// The view of `b` after a `kill_process_cpu_to_idle` step on a cpu of `b` is `kill_process_cpu_to_idle_post_view` of its view before.
pub proof fn kill_process_cpu_to_idle_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_kill_running_victim_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_cpu_to_idle_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_cpu_to_idle_post_view(domain_view(u, b), cpu_id)) by {
        reveal(kill_process_cpu_to_idle_post_view); reveal(kill_process_kill_running_victim_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_running_thread_cpu_wf);
        kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    };
}

/// Equal views of `b` and the same forcing of the cpu running a process kill's victim to idle, taken by a cpu of `b` in both
/// states, give equal views of `b` afterwards.
pub proof fn kill_process_cpu_to_idle_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_kill_running_victim_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_kill_running_victim_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessCpuToIdle, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessCpuToIdle, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessCpuToIdle, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_cpu_to_idle_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_cpu_to_idle_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same kill of a process kill's zombie victim, taken by a cpu of `b` in both states, give equal views
/// of `b` afterwards.
pub proof fn kill_process_zombie_victim_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_kill_zombie_victim_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_kill_zombie_victim_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessZombieVictim, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessZombieVictim, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessZombieVictim, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let victim_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).1->Thread_thrd_ptr;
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a `kill_process_unlink` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_unlink_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let killer = v.threads[killer_ptr];
    let (prc_ptr, stage) = kill_process_record_of(killer.syscall_progress->Some_0);
    let victim_ptr = stage->Thread_thrd_ptr;
    let victim = v.threads[victim_ptr];
    DomainView {
        processes: v.processes.insert(prc_ptr, kill_process_absorb_thread(v.processes[prc_ptr], victim_ptr, victim)),
        threads: v.threads.insert(victim_ptr, ThreadU { state: ThreadState::KILLED, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..victim })
            .insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Walk)), ..v
    }
}

/// The view of `b` after a `kill_process_unlink` step on a cpu of `b` is `kill_process_unlink_post_view` of its view before.
pub proof fn kill_process_unlink_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_unlink_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_unlink_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_unlink_post_view(domain_view(u, b), cpu_id)) by { reveal(kill_process_unlink_post_view); reveal(kill_process_unlink_step); reveal(kernel_u_process_threads_wf); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); };
}

/// Equal views of `b` and the same unlink of a process kill's victim, taken by a cpu of `b` in both states, give equal views of
/// `b` afterwards.
pub proof fn kill_process_unlink_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_unlink_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_unlink_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessUnlink, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessUnlink, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessUnlink, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_unlink_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_unlink_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    reveal(kill_process_middle_step_pre); reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_endpoint_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let container = old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[container].uppertree_seq.contains(a));
        }
    };
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
        let thread = old_u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|index: int| #![trigger dropped.contains(index)] dropped.contains(index) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
            let ep_ptr = thread.edp_descriptors[index]->Some_0;
            assert forall|t2: RwLockThreadPtr, i: int| #![trigger old_u.thrd_mp[t2].edp_descriptors[i]]
                old_u.thrd_mp.dom().contains(t2) && in_domain(old_u, b, old_u.thrd_mp[t2].owning_ctn) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
                implies old_u.thrd_mp[t2].edp_descriptors[i] != Some(ep_ptr) by {
                if old_u.thrd_mp[t2].edp_descriptors[i] == Some(ep_ptr) { assert(old_u.edp_mp[ep_ptr].owning_thrds.contains((t2, i as EndpointIdx))); }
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
    let ep_ptr = thread.edp_descriptors[index]->Some_0;
    DomainView {
        threads: v.threads.insert(thrd_ptr, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread }),
        endpoints: if v.endpoints.dom().contains(ep_ptr) {
            v.endpoints.insert(ep_ptr, EndpointU { owning_thrds: v.endpoints[ep_ptr].owning_thrds.remove((thrd_ptr, index as EndpointIdx)), ..v.endpoints[ep_ptr] })
        } else { v.endpoints },
        held_endpoints: Map::new(v.held_endpoints.dom(), |t: RwLockThreadPtr| Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int|
            if t == thrd_ptr && i == index { None } else if v.threads[t].edp_descriptors[i] == Some(ep_ptr) {
                Some(EndpointU { owning_thrds: v.held_endpoints[t][i]->Some_0.owning_thrds.remove((thrd_ptr, index as EndpointIdx)), ..v.held_endpoints[t][i]->Some_0 })
            } else { v.held_endpoints[t][i] })),
        ..v
    }
}

/// The view of `b` after a killed thread releases one descriptor in a process kill on a cpu of `b` is
/// `kill_process_descriptor_dropped_post_view` of its view before.
pub proof fn kill_process_descriptor_dropped_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kernel_u_killed_thread_reclaim_within_container(u, n, cpu_id, u.prc_mp[kill_process_target(u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_descriptor_dropped(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_descriptor_dropped_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessDescriptorDropped, u, n, cpu_id, b)),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    let choice = step_choice(StepLabel::KillProcessDescriptorDropped, u, n, cpu_id, b);
    let thrd_ptr = choice->Reclaim_0;
    let index = choice->Reclaim_1;
    let thread = u.thrd_mp[thrd_ptr];
    let ep_ptr = thread.edp_descriptors[index]->Some_0;
    let endpoint = u.edp_mp[ep_ptr];
    kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(u, n, cpu_id);
    kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    assert(u.edp_mp.dom().contains(ep_ptr) && n == (KernelU {
        thrd_mp: u.thrd_mp.insert(thrd_ptr, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread }),
        edp_mp: u.edp_mp.insert(ep_ptr, EndpointU { owning_thrds: endpoint.owning_thrds.remove((thrd_ptr, index as EndpointIdx)), ..endpoint }),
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
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kernel_u_killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.prc_mp[kill_process_target(u1, cpu_id)].owning_ctn),
        kernel_u_killed_thread_descriptor_dropped(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kernel_u_killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.prc_mp[kill_process_target(u2, cpu_id)].owning_ctn),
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
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_descriptor_dropped(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_descriptor_dropped);
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let thread = old_u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies isolated(new_u, a, b) by {
            assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom());
            thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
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
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    reveal(kill_process_middle_step_pre); reveal(kernel_u_killed_thread_caller_woken);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let container = old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[container].uppertree_seq.contains(a));
        }
    };
    let woken = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].state is WAITING_REPLY && new_u.thrd_mp[t].state is SCHEDULED);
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
    let container = v.containers[caller.owning_ctn];
    DomainView {
        containers: v.containers.insert(caller.owning_ctn, ContainerU {
            run_queues: container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(caller_ptr)), ..container
        }),
        threads: v.threads.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller
        }),
        ..v
    }
}

/// The view of `b` after the caller of a killed thread is woken in a process kill on a cpu of `b` is
/// `kill_process_caller_woken_post_view` of its view before.
pub proof fn kill_process_caller_woken_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kernel_u_killed_thread_reclaim_within_container(u, n, cpu_id, u.prc_mp[kill_process_target(u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_caller_woken(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_caller_woken_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessCallerWoken, u, n, cpu_id, b)),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    let woken = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u.thrd_mp[t].state is WAITING_REPLY && n.thrd_mp[t].state is SCHEDULED);
    let caller_ptr = kill_process_least_usize(woken);
    let caller = u.thrd_mp[caller_ptr];
    let thrd_ptr = caller.callee->Some_0;
    let thread = u.thrd_mp[thrd_ptr];
    let container = u.ctn_mp[caller.owning_ctn];
    assert(woken.len() == 1) by { reveal(kernel_u_killed_thread_caller_woken); };
    kill_process_nonempty_implies_least_usize_member(woken);
    kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
    assert(u.thrd_mp.dom().contains(thrd_ptr) && thread.caller == Some(caller_ptr) && thread.state is KILLED && n == (KernelU {
        ctn_mp: u.ctn_mp.insert(caller.owning_ctn, ContainerU {
            run_queues: container.run_queues.update(cpu_id as int, container.run_queues[cpu_id as int].push(caller_ptr)), ..container
        }),
        thrd_mp: u.thrd_mp.insert(thrd_ptr, ThreadU { caller: None, ..thread }).insert(caller_ptr, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(callee_exited_result(caller.state)), ..caller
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
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kernel_u_killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.prc_mp[kill_process_target(u1, cpu_id)].owning_ctn),
        kernel_u_killed_thread_caller_woken(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kernel_u_killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.prc_mp[kill_process_target(u2, cpu_id)].owning_ctn),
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
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_caller_woken(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_caller_woken);
    let woken = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| old_u.thrd_mp[t].state is WAITING_REPLY && new_u.thrd_mp[t].state is SCHEDULED);
    assert forall|t: RwLockThreadPtr| #![trigger woken.contains(t)] woken.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(woken =~= Set::<RwLockThreadPtr>::empty()); }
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
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    reveal(kill_process_middle_step_pre); reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_u_object_page_owner_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let container = old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[container].uppertree_seq.contains(a));
        }
    };
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    assert forall|dangling_ptr: RwLockThreadPtr| #![trigger removed.contains(dangling_ptr)] removed.contains(dangling_ptr) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {};
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same reclaim of a killed dangling thread, taken by a cpu of `b` in both states for the same thread,
/// give equal views of `b` afterwards.
pub proof fn kill_process_dangling_reclaimed_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kernel_u_killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.prc_mp[kill_process_target(u1, cpu_id)].owning_ctn),
        kernel_u_dangling_thread_reclaimed(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kernel_u_killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.prc_mp[kill_process_target(u2, cpu_id)].owning_ctn),
        kernel_u_dangling_thread_reclaimed(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDanglingReclaimed, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDanglingReclaimed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDanglingReclaimed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    let post = |v: DomainView, choice: StepChoice| {
        let dangling_ptr = choice->Reclaim_0;
        let dangling = v.threads[dangling_ptr];
        DomainView {
            containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_thrds: if c == dangling.owning_ctn { v.containers[c].owned_thrds.remove(dangling_ptr) } else { v.containers[c].owned_thrds },
                quota_4k: if v.containers[c].owned_pgs.contains(dangling_ptr) { (v.containers[c].quota_4k + 1) as usize } else { v.containers[c].quota_4k },
                ..v.containers[c]
            }),
            threads: v.threads.remove(dangling_ptr), held_endpoints: v.held_endpoints.remove(dangling_ptr), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillProcessDanglingReclaimed, u1, n1, cpu_id, b))) by {
        reveal(kernel_u_dangling_thread_reclaimed); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u1.thrd_mp.dom().difference(n1.thrd_mp.dom()));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillProcessDanglingReclaimed, u2, n2, cpu_id, b))) by {
        reveal(kernel_u_dangling_thread_reclaimed); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u2.thrd_mp.dom().difference(n2.thrd_mp.dom()));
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
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_dangling_thread_reclaimed(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_dangling_thread_reclaimed); reveal(kernel_u_endpoint_ownership_wf);
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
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
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_last_descriptor_released(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    reveal(kill_process_middle_step_pre); reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released);
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_object_page_owner_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let container = old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[container].uppertree_seq.contains(a));
        }
    };
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
        let thread = old_u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|index: int| #![trigger dropped.contains(index)] dropped.contains(index) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
            let ep_ptr = thread.edp_descriptors[index]->Some_0;
            assert forall|t2: RwLockThreadPtr, i: int| #![trigger old_u.thrd_mp[t2].edp_descriptors[i]]
                old_u.thrd_mp.dom().contains(t2) && in_domain(old_u, b, old_u.thrd_mp[t2].owning_ctn) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
                implies old_u.thrd_mp[t2].edp_descriptors[i] != Some(ep_ptr) by {
                if old_u.thrd_mp[t2].edp_descriptors[i] == Some(ep_ptr) { assert(old_u.edp_mp[ep_ptr].owning_thrds.contains((t2, i as EndpointIdx))); }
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
        forall|t: RwLockThreadPtr, i: int| #![trigger u.thrd_mp[t].edp_descriptors[i]]
            u.thrd_mp.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS && (t != thrd_ptr || i != index)
            ==> u.thrd_mp[t].edp_descriptors[i] != u.thrd_mp[thrd_ptr].edp_descriptors[index],
{
    reveal(kernel_u_endpoint_released); reveal(kernel_u_endpoint_ownership_wf);
    let ep_ptr = u.thrd_mp[thrd_ptr].edp_descriptors[index]->Some_0;
    assert forall|t: RwLockThreadPtr, i: int| #![trigger u.thrd_mp[t].edp_descriptors[i]]
        u.thrd_mp.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS && (t != thrd_ptr || i != index)
        implies u.thrd_mp[t].edp_descriptors[i] != u.thrd_mp[thrd_ptr].edp_descriptors[index] by {
        if u.thrd_mp[t].edp_descriptors[i] == Some(ep_ptr) { assert(u.edp_mp[ep_ptr].owning_thrds.contains((t, i as EndpointIdx))); }
    };
}

/// Equal views of `b` and the same release of an endpoint by a killed thread, taken by a cpu of `b` in both states for the same
/// thread, give equal views of `b` afterwards. The endpoint may lie outside `b`; only the releasing thread holds it.
pub proof fn kill_process_endpoint_released_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kernel_u_killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.prc_mp[kill_process_target(u1, cpu_id)].owning_ctn),
        kernel_u_killed_thread_last_descriptor_released(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kernel_u_killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.prc_mp[kill_process_target(u2, cpu_id)].owning_ctn),
        kernel_u_killed_thread_last_descriptor_released(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessEndpointReleased, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessEndpointReleased, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessEndpointReleased, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    let post = |v: DomainView, choice: StepChoice| {
        let thrd_ptr = choice->Reclaim_0;
        let index = choice->Reclaim_1;
        let thread = v.threads[thrd_ptr];
        let ep_ptr = thread.edp_descriptors[index]->Some_0;
        let endpoint = v.held_endpoints[thrd_ptr][index]->Some_0;
        DomainView {
            containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_edps: if c == endpoint.owning_ctn { v.containers[c].owned_edps.remove(ep_ptr) } else { v.containers[c].owned_edps },
                quota_4k: if v.containers[c].owned_pgs.contains(ep_ptr) { (v.containers[c].quota_4k + 1) as usize } else { v.containers[c].quota_4k },
                ..v.containers[c]
            }),
            threads: v.threads.insert(thrd_ptr, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread }),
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
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_last_descriptor_released(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_endpoint_ownership_wf);
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let thread = old_u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies memory_iso(new_u, a, b) by {
            process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
            memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
        };
        if !isolated(new_u, a, b) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !isolated(new_u, a, b) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// The killer's process of a process kill on a cpu of `a` lies in `a`.
pub proof fn kill_process_step_pre_implies_killer_process_in_domain(u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(a), steps_in_domain(u, cpu_id, a), kill_process_middle_step_pre(u, cpu_id),
    ensures
        u.prc_mp.dom().contains(u.cpu_arr[cpu_id as int].current_prc->Some_0),
        u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].owning_ctn == u.cpu_arr[cpu_id as int].owning_ctn,
        in_domain(u, a, u.prc_mp[u.cpu_arr[cpu_id as int].current_prc->Some_0].owning_ctn),
{ reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_ownership_wf); }

/// Reclaiming a killed dangling thread of the target's container in `a`, in a process kill on a cpu of `a` that credits the
/// killer's process, removes that thread from its container and raises the 4K quota of the killer's process, both of `a`, so it
/// leaves the view of `b` unchanged.
pub proof fn kill_process_dangling_reclaimed_to_killer_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_dangling_thread_reclaimed_refunding_killer_process(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    reveal(kill_process_middle_step_pre); reveal(kernel_u_dangling_thread_reclaimed_refunding_killer_process);
    kill_process_step_pre_implies_killer_and_target_in_domain(old_u, cpu_id, a);
    kill_process_step_pre_implies_killer_process_in_domain(old_u, cpu_id, a);
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    assert forall|dangling_ptr: RwLockThreadPtr| #![trigger removed.contains(dangling_ptr)] removed.contains(dangling_ptr) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {};
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same reclaim of a killed dangling thread crediting the killer's process, taken by a cpu of `b` in
/// both states for the same thread, give equal views of `b` afterwards.
pub proof fn kill_process_dangling_reclaimed_to_killer_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kernel_u_killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.prc_mp[kill_process_target(u1, cpu_id)].owning_ctn),
        kernel_u_dangling_thread_reclaimed_refunding_killer_process(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kernel_u_killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.prc_mp[kill_process_target(u2, cpu_id)].owning_ctn),
        kernel_u_dangling_thread_reclaimed_refunding_killer_process(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessDanglingReclaimedToKiller, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessDanglingReclaimedToKiller, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessDanglingReclaimedToKiller, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    let post = |v: DomainView, choice: StepChoice| {
        let dangling_ptr = choice->Reclaim_0;
        let dangling = v.threads[dangling_ptr];
        let killer_prc_ptr = v.cpus[cpu_id as int]->Some_0.current_prc->Some_0;
        let killer_process = v.processes[killer_prc_ptr];
        DomainView {
            containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_thrds: if c == dangling.owning_ctn { v.containers[c].owned_thrds.remove(dangling_ptr) } else { v.containers[c].owned_thrds }, ..v.containers[c]
            }),
            processes: v.processes.insert(killer_prc_ptr, ProcessU { quota_4k: (killer_process.quota_4k + 1) as usize, ..killer_process }),
            threads: v.threads.remove(dangling_ptr), held_endpoints: v.held_endpoints.remove(dangling_ptr), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillProcessDanglingReclaimedToKiller, u1, n1, cpu_id, b))) by {
        reveal(kernel_u_dangling_thread_reclaimed_refunding_killer_process); kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b);
        kill_process_step_pre_implies_killer_process_in_domain(u1, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u1.thrd_mp.dom().difference(n1.thrd_mp.dom()));
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillProcessDanglingReclaimedToKiller, u2, n2, cpu_id, b))) by {
        reveal(kernel_u_dangling_thread_reclaimed_refunding_killer_process); kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b);
        kill_process_step_pre_implies_killer_process_in_domain(u2, cpu_id, b);
        kill_process_nonempty_implies_least_usize_member(u2.thrd_mp.dom().difference(n2.thrd_mp.dom()));
    };
}

/// The step of `kill_process_dangling_reclaimed_to_killer_step_lr` preserves isolation, as `kill_process_dangling_reclaimed_step_iso`.
pub proof fn kill_process_dangling_reclaimed_to_killer_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        kernel_u_ownership_wf(new_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_dangling_thread_reclaimed_refunding_killer_process(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_dangling_thread_reclaimed_refunding_killer_process); reveal(kernel_u_endpoint_ownership_wf);
    let removed = old_u.thrd_mp.dom().difference(new_u.thrd_mp.dom());
    assert forall|t: RwLockThreadPtr| #![trigger removed.contains(t)] removed.contains(t) implies isolated(new_u, a, b) by {
        process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
        memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    };
    if !isolated(new_u, a, b) { assert(removed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// An endpoint that thread `thrd_ptr` releases at descriptor `index`, crediting the killer's process, is held at no other descriptor.
pub proof fn kill_process_endpoint_released_to_killer_implies_no_other_holder(u: KernelU, n: KernelU, thrd_ptr: RwLockThreadPtr, index: int, cpu_id: CpuId)
    requires
        kernel_u_endpoint_ownership_wf(u), kernel_u_endpoint_released_refunding_killer_process(u, n, thrd_ptr, index, cpu_id), 0 <= index < MAX_NUM_ENDPOINT_DESCRIPTORS,
    ensures
        forall|t: RwLockThreadPtr, i: int| #![trigger u.thrd_mp[t].edp_descriptors[i]]
            u.thrd_mp.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS && (t != thrd_ptr || i != index)
            ==> u.thrd_mp[t].edp_descriptors[i] != u.thrd_mp[thrd_ptr].edp_descriptors[index],
{
    reveal(kernel_u_endpoint_released_refunding_killer_process); reveal(kernel_u_endpoint_ownership_wf);
    let ep_ptr = u.thrd_mp[thrd_ptr].edp_descriptors[index]->Some_0;
    assert forall|t: RwLockThreadPtr, i: int| #![trigger u.thrd_mp[t].edp_descriptors[i]]
        u.thrd_mp.dom().contains(t) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS && (t != thrd_ptr || i != index)
        implies u.thrd_mp[t].edp_descriptors[i] != u.thrd_mp[thrd_ptr].edp_descriptors[index] by {
        if u.thrd_mp[t].edp_descriptors[i] == Some(ep_ptr) { assert(u.edp_mp[ep_ptr].owning_thrds.contains((t, i as EndpointIdx))); }
    };
}

/// A killed thread of the target's container in `a` releasing the last reference of an endpoint, in a process kill on a cpu of `a`
/// that credits the killer's process, changes only that thread and the killer's process, both of `a`, and removes the endpoint,
/// which `b` neither owns nor holds, so it leaves the view of `b` unchanged.
pub proof fn kill_process_endpoint_released_to_killer_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); reveal(kernel_u_endpoint_released_refunding_killer_process);
    reveal(kernel_u_endpoint_ownership_wf); reveal(kernel_u_object_page_owner_wf);
    kill_process_step_pre_implies_killer_and_target_in_domain(old_u, cpu_id, a);
    kill_process_step_pre_implies_killer_process_in_domain(old_u, cpu_id, a);
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
        let thread = old_u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|index: int| #![trigger dropped.contains(index)] dropped.contains(index) implies domain_view(new_u, b) =~~= domain_view(old_u, b) by {
            let ep_ptr = thread.edp_descriptors[index]->Some_0;
            assert forall|t2: RwLockThreadPtr, i: int| #![trigger old_u.thrd_mp[t2].edp_descriptors[i]]
                old_u.thrd_mp.dom().contains(t2) && in_domain(old_u, b, old_u.thrd_mp[t2].owning_ctn) && 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS
                implies old_u.thrd_mp[t2].edp_descriptors[i] != Some(ep_ptr) by {
                if old_u.thrd_mp[t2].edp_descriptors[i] == Some(ep_ptr) { assert(old_u.edp_mp[ep_ptr].owning_thrds.contains((t2, i as EndpointIdx))); }
            };
        };
        if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(dropped =~= Set::<int>::empty()); }
    };
    if !(domain_view(new_u, b) =~~= domain_view(old_u, b)) { assert(changed =~= Set::<RwLockThreadPtr>::empty()); }
}

/// Equal views of `b` and the same endpoint release crediting the killer's process, taken by a cpu of `b` in both states for the
/// same thread, give equal views of `b` afterwards.
pub proof fn kill_process_endpoint_released_to_killer_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kernel_u_killed_thread_reclaim_within_container(u1, n1, cpu_id, u1.prc_mp[kill_process_target(u1, cpu_id)].owning_ctn),
        kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kernel_u_killed_thread_reclaim_within_container(u2, n2, cpu_id, u2.prc_mp[kill_process_target(u2, cpu_id)].owning_ctn),
        kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessEndpointReleasedToKiller, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessEndpointReleasedToKiller, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessEndpointReleasedToKiller, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    let post = |v: DomainView, choice: StepChoice| {
        let thrd_ptr = choice->Reclaim_0;
        let index = choice->Reclaim_1;
        let thread = v.threads[thrd_ptr];
        let ep_ptr = thread.edp_descriptors[index]->Some_0;
        let endpoint = v.held_endpoints[thrd_ptr][index]->Some_0;
        let killer_prc_ptr = v.cpus[cpu_id as int]->Some_0.current_prc->Some_0;
        let killer_process = v.processes[killer_prc_ptr];
        DomainView {
            containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
                owned_edps: if c == endpoint.owning_ctn { v.containers[c].owned_edps.remove(ep_ptr) } else { v.containers[c].owned_edps }, ..v.containers[c]
            }),
            processes: v.processes.insert(killer_prc_ptr, ProcessU { quota_4k: (killer_process.quota_4k + 1) as usize, ..killer_process }),
            threads: v.threads.insert(thrd_ptr, ThreadU { edp_descriptors: thread.edp_descriptors.update(index, None), ..thread }),
            endpoints: v.endpoints.remove(ep_ptr), held_endpoints: v.held_endpoints.insert(thrd_ptr, v.held_endpoints[thrd_ptr].update(index, None)), ..v
        }
    };
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillProcessEndpointReleasedToKiller, u1, n1, cpu_id, b))) by {
        let choice = step_choice(StepLabel::KillProcessEndpointReleasedToKiller, u1, n1, cpu_id, b);
        reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(u1, n1, cpu_id);
        kill_process_step_pre_implies_killer_and_target_in_domain(u1, cpu_id, b); kill_process_step_pre_implies_killer_process_in_domain(u1, cpu_id, b);
        kill_process_endpoint_released_to_killer_implies_no_other_holder(u1, n1, choice->Reclaim_0, choice->Reclaim_1, cpu_id);
        reveal(kernel_u_endpoint_released_refunding_killer_process);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillProcessEndpointReleasedToKiller, u2, n2, cpu_id, b))) by {
        let choice = step_choice(StepLabel::KillProcessEndpointReleasedToKiller, u2, n2, cpu_id, b);
        reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); kill_process_descriptor_release_implies_least_thread_and_descriptor_taken(u2, n2, cpu_id);
        kill_process_step_pre_implies_killer_and_target_in_domain(u2, cpu_id, b); kill_process_step_pre_implies_killer_process_in_domain(u2, cpu_id, b);
        kill_process_endpoint_released_to_killer_implies_no_other_holder(u2, n2, choice->Reclaim_0, choice->Reclaim_1, cpu_id);
        reveal(kernel_u_endpoint_released_refunding_killer_process);
    };
}

/// The step of `kill_process_endpoint_released_to_killer_step_lr` preserves isolation, as `kill_process_endpoint_released_step_iso`.
pub proof fn kill_process_endpoint_released_to_killer_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kernel_u_killed_thread_reclaim_within_container(old_u, new_u, cpu_id, old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn),
        kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); reveal(kernel_u_endpoint_released_refunding_killer_process);
    let changed = old_u.thrd_mp.dom().filter(|t: RwLockThreadPtr| new_u.thrd_mp[t] != old_u.thrd_mp[t]);
    assert forall|t: RwLockThreadPtr| #![trigger changed.contains(t)] changed.contains(t) implies isolated(new_u, a, b) by {
        let thread = old_u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| new_u.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert forall|j: int| #![trigger dropped.contains(j)] dropped.contains(j) implies isolated(new_u, a, b) by {
            assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom() && new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom() && new_u.prc_mp.dom() =~= old_u.prc_mp.dom());
            thread_exit_holders_shrunk_implies_isolated_preserved(old_u, new_u, a, b);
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
        kill_process_reclaim_step_pre(old_u, cpu_id, KillStage::Reclaim { flushed: true }),
        kill_process_unown_functions_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kernel_u_process_pci_functions_released);
    reveal(kill_process_middle_step_pre); reveal(kill_process_unown_functions_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_pci_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target_ptr = kill_process_target(old_u, cpu_id);
    let target = old_u.prc_mp[target_ptr];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
    assert forall|q: RwLockProcessPtr, bdf: PciBdf| #![trigger old_u.prc_mp[q].pt->Some_0.pci_functions.dom().contains(bdf)]
        old_u.prc_mp.dom().contains(q) && in_domain(old_u, b, old_u.prc_mp[q].owning_ctn) && old_u.prc_mp[q].pt is Some
            && old_u.prc_mp[q].pt->Some_0.pci_functions.dom().contains(bdf)
        implies new_u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] == old_u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] by {
        if target.pt->Some_0.pci_functions.dom().contains(bdf) {
            assert(old_u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(target_ptr));
        }
    };
}

/// Releasing the PCI functions of a process kill's target leaves the attach state of every function another process holds.
pub proof fn kill_process_unown_functions_implies_other_functions_attached_unchanged(u: KernelU, n: KernelU, cpu_id: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_process_middle_step_pre(u, cpu_id), kill_process_reclaim_step_pre(u, cpu_id, KillStage::Reclaim { flushed: true }),
        kill_process_unown_functions_step(u, n, cpu_id),
    ensures
        forall|q: RwLockProcessPtr, bdf: PciBdf| #![trigger u.prc_mp[q].pt->Some_0.pci_functions.dom().contains(bdf)]
            u.prc_mp.dom().contains(q) && q != kill_process_target(u, cpu_id) && u.prc_mp[q].pt is Some && u.prc_mp[q].pt->Some_0.pci_functions.dom().contains(bdf)
            ==> n.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] == u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int],
{
    reveal(kernel_u_process_pci_functions_released);
    reveal(kill_process_middle_step_pre); reveal(kill_process_unown_functions_step); reveal(kernel_u_pci_ownership_wf);
    let target_ptr = kill_process_target(u, cpu_id);
    assert forall|q: RwLockProcessPtr, bdf: PciBdf| #![trigger u.prc_mp[q].pt->Some_0.pci_functions.dom().contains(bdf)]
        u.prc_mp.dom().contains(q) && q != target_ptr && u.prc_mp[q].pt is Some && u.prc_mp[q].pt->Some_0.pci_functions.dom().contains(bdf)
        implies n.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] == u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] by {
        if u.prc_mp[target_ptr].pt->Some_0.pci_functions.dom().contains(bdf) { assert(u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(target_ptr)); }
    };
}

/// Equal views of `b` and the same release of a process kill target's PCI functions, taken by a cpu of `b` in both states, give
/// equal views of `b` afterwards.
pub proof fn kill_process_unown_functions_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_reclaim_step_pre(u1, cpu_id, KillStage::Reclaim { flushed: true }),
        kill_process_unown_functions_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_reclaim_step_pre(u2, cpu_id, KillStage::Reclaim { flushed: true }),
        kill_process_unown_functions_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessUnownFunctions, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessUnownFunctions, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessUnownFunctions, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(kernel_u_process_pci_functions_released);
    let post = |v: DomainView| {
        let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        DomainView {
            processes: v.processes.insert(prc_ptr, ProcessU {
                pt: Some(PageTableU { pci_functions: Map::empty(), ..target.pt->Some_0 }),
                it: match target.it { Some(t) => Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, ..t }), None => None },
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
        kill_process_reclaim_step_pre(old_u, cpu_id, KillStage::Reclaim { flushed: true }),
        kill_process_unown_functions_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_process_pci_functions_released);
    assert({
        &&& new_u.prc_mp.dom() =~= old_u.prc_mp.dom()
        &&& new_u.ctn_mp == old_u.ctn_mp && new_u.thrd_mp == old_u.thrd_mp && new_u.edp_mp == old_u.edp_mp
        &&& forall|p: RwLockProcessPtr| #![trigger new_u.prc_mp[p]] old_u.prc_mp.dom().contains(p) ==> new_u.prc_mp[p].owning_ctn == old_u.prc_mp[p].owning_ctn
            && (new_u.prc_mp[p].pt is Some) == (old_u.prc_mp[p].pt is Some)
            && new_u.prc_mp[p].pt->Some_0.mapping_4k == old_u.prc_mp[p].pt->Some_0.mapping_4k
            && new_u.prc_mp[p].pt->Some_0.mapping_2m == old_u.prc_mp[p].pt->Some_0.mapping_2m
            && new_u.prc_mp[p].pt->Some_0.mapping_1g == old_u.prc_mp[p].pt->Some_0.mapping_1g
            && (new_u.prc_mp[p].it is Some) == (old_u.prc_mp[p].it is Some)
            && new_u.prc_mp[p].it->Some_0.mapping_4k == old_u.prc_mp[p].it->Some_0.mapping_4k
            && new_u.prc_mp[p].it->Some_0.mapping_2m == old_u.prc_mp[p].it->Some_0.mapping_2m
            && new_u.prc_mp[p].it->Some_0.mapping_1g == old_u.prc_mp[p].it->Some_0.mapping_1g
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a `kill_process_lock_table` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_lock_table_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let killer = v.threads[killer_ptr];
    let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
    let target = v.processes[prc_ptr];
    DomainView {
        processes: v.processes.insert(prc_ptr, ProcessU { pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..target.pt->Some_0 }), ..target }),
        threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Reclaim { flushed: false })), ..v
    }
}

/// The view of `b` after a `kill_process_lock_table` step on a cpu of `b` is `kill_process_lock_table_post_view` of its view before.
pub proof fn kill_process_lock_table_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_lock_table_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_lock_table_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_lock_table_post_view(domain_view(u, b), cpu_id)) by { reveal(kill_process_lock_table_post_view); reveal(kill_process_lock_table_step); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); };
}

/// Equal views of `b` and the same lock of a process kill target's page table, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards.
pub proof fn kill_process_lock_table_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_lock_table_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_lock_table_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessLockTable, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessLockTable, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessLockTable, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_lock_table_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_lock_table_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a `kill_process_table_hidden` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_table_hidden_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).0;
    let target = v.processes[prc_ptr];
    DomainView {
        processes: if choice->Held_0 { v.processes.insert(prc_ptr, ProcessU { pt: Some(kill_process_lowest_l4_hidden(target.pt->Some_0)), ..target }) }
            else { v.processes },
        ..v
    }
}

/// The view of `b` after a `kill_process_table_hidden` step on a cpu of `b` is `kill_process_table_hidden_post_view` of its view before.
pub proof fn kill_process_table_hidden_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_hide_table_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_table_hidden_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessTableHidden, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= kill_process_table_hidden_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessTableHidden, u, n, cpu_id, b))) by {
        reveal(kill_process_table_hidden_post_view); reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
        kill_process_table_hidden_implies_lowest_l4_hidden(u, n, kill_process_target(u, cpu_id));
    };
}

/// Equal views of `b` and the same root-entry hiding of a process kill target's page table, taken by a cpu of `b` in both states
/// and either changing the table in both or in neither, give equal views of `b` afterwards.
pub proof fn kill_process_table_hidden_steps_from_equal_views_and_hiding_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_hide_table_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_hide_table_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessTableHidden, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessTableHidden, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessTableHidden, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_table_hidden_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_table_hidden_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
        kernel_u_cpu_tlb_pcid_flushed(old_u, new_u, old_u.prc_mp[kill_process_target(old_u, cpu_id)].pcid, None),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_cpu_tlb_pcid_flushed); }

/// Equal views of `b` and the same process kill TLB flush, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn kill_process_tlb_cleared_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_flush_step_pre(u1, cpu_id),
        kernel_u_cpu_tlb_pcid_flushed(u1, n1, u1.prc_mp[kill_process_target(u1, cpu_id)].pcid, None), kill_process_tlb_flushed_cpus_in_step_or_running(u1, n1, kill_process_target(u1, cpu_id)),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_flush_step_pre(u2, cpu_id),
        kernel_u_cpu_tlb_pcid_flushed(u2, n2, u2.prc_mp[kill_process_target(u2, cpu_id)].pcid, None), kill_process_tlb_flushed_cpus_in_step_or_running(u2, n2, kill_process_target(u2, cpu_id)),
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
        kernel_u_cpu_tlb_pcid_flushed(old_u, new_u, old_u.prc_mp[kill_process_target(old_u, cpu_id)].pcid, None),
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
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_flush_step_pre(u1, cpu_id), kill_process_record_flush_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_flush_step_pre(u2, cpu_id), kill_process_record_flush_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessFlushed, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessFlushed, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessFlushed, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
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
    reveal(kill_process_record_flush_step); assert(old_u.thrd_mp.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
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
    reveal(kernel_u_process_iommu_leaf_removed);
    reveal(kill_process_middle_step_pre); reveal(kill_process_iommu_leaf_step);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
}

/// Equal views of `b` and the same process kill IOMMU leaf step, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards: the step removes the least mapped IOVA of the target, which lies in `b`.
pub proof fn kill_process_iommu_leaf_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_iommu_leaf_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_iommu_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessIommuLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessIommuLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessIommuLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    reveal(kernel_u_process_iommu_leaf_removed);
    let post = |v: DomainView| {
        let prc_ptr = kill_process_record_of(v.threads[v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0].syscall_progress->Some_0).0;
        let target = v.processes[prc_ptr];
        let iommu_table = target.it->Some_0;
        DomainView {
            processes: v.processes.insert(prc_ptr, ProcessU {
                it: Some(PageTableU { mapping_4k: iommu_table.mapping_4k.remove(kill_process_least_usize(iommu_table.mapping_4k.dom())), ..iommu_table }), ..target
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
    reveal(kernel_u_process_iommu_leaf_removed);
    reveal(kill_process_middle_step_pre); reveal(kill_process_iommu_leaf_step);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Refunding 4K, 2M, or 1G quota of a process kill on a cpu of `a` raises the quota of the container of the target, which lies in `a`,
/// or of an ancestor of it, neither of which lies in `b`, or of the killer's process, which lies in `a`.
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
    reveal(kernel_u_process_quota_increased);
    kill_process_step_pre_implies_killer_process_in_domain(old_u, cpu_id, a);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let container = old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[container].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a `kill_process_refund` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_refund_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let killer_prc_ptr = v.cpus[cpu_id as int]->Some_0.current_prc->Some_0;
    let killer_quotas = choice->KillQuotas_1;
    DomainView {
        containers: Map::new(v.containers.dom(), |c: RwLockContainerPtr| ContainerU {
            quota_4k: choice->KillQuotas_0[c].0, quota_2m: choice->KillQuotas_0[c].1, quota_1g: choice->KillQuotas_0[c].2, ..v.containers[c]
        }),
        processes: v.processes.insert(killer_prc_ptr, ProcessU {
            quota_4k: killer_quotas.0, quota_2m: killer_quotas.1, quota_1g: killer_quotas.2, ..v.processes[killer_prc_ptr]
        }),
        ..v
    }
}

/// The view of `b` after a `kill_process_refund` step on a cpu of `b` is `kill_process_refund_post_view` of its view before.
pub proof fn kill_process_refund_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_refund_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_refund_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessRefund, u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= kill_process_refund_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessRefund, u, n, cpu_id, b))) by {
        reveal(kill_process_refund_post_view); reveal(kill_process_refund_step); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_1g_increased);
        reveal(kernel_u_process_quota_increased); kill_process_step_pre_implies_killer_process_in_domain(u, cpu_id, b);
    };
}

/// Equal views of `b` and the same process kill refund, taken by a cpu of `b` in both states and leaving the same quotas to the
/// containers of `b` and to the killer's process, give equal views of `b` afterwards.
pub proof fn kill_process_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_refund_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_refund_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessRefund, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessRefund, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessRefund, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_refund_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_refund_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `kill_process_refund_step_lr` preserves isolation: it changes only container or process quotas.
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
    reveal(kernel_u_process_quota_increased);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Returning one size of the quota of the target of a process kill on a cpu of `a`, which lies in `a`, to its container or to the
/// killer's process changes only the target, its container, the killer's process, and the killer, so it leaves the view of `b`
/// unchanged.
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
    kill_process_step_pre_implies_killer_process_in_domain(old_u, cpu_id, a);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let container = old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[container].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a process kill on a cpu of `b` returns one size of its target's quota, from its view `v` before.
#[verifier::opaque]
pub open spec fn kill_process_quota_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let killer = v.threads[killer_ptr];
    let (prc_ptr, stage) = kill_process_record_of(killer.syscall_progress->Some_0);
    let target = v.processes[prc_ptr];
    let container = v.containers[target.owning_ctn];
    let size = kill_process_quota_stage_after(stage)->Some_0->Quota_returned;
    let killer_prc_ptr = v.cpus[cpu_id as int]->Some_0.current_prc->Some_0;
    let killer_process = v.processes[killer_prc_ptr];
    let to_killer_process = killer.syscall_progress->Some_0 is KillProcess && target.owning_ctn == killer_process.owning_ctn;
    DomainView {
        containers: if to_killer_process { v.containers } else { v.containers.insert(target.owning_ctn, match size {
            PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + target.quota_4k) as usize, ..container },
            PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + target.quota_2m) as usize, ..container },
            PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + target.quota_1g) as usize, ..container },
        }) },
        processes: (if to_killer_process { v.processes.insert(killer_prc_ptr, match size {
            PageSize::SZ4k => ProcessU { quota_4k: (killer_process.quota_4k + target.quota_4k) as usize, ..killer_process },
            PageSize::SZ2m => ProcessU { quota_2m: (killer_process.quota_2m + target.quota_2m) as usize, ..killer_process },
            PageSize::SZ1g => ProcessU { quota_1g: (killer_process.quota_1g + target.quota_1g) as usize, ..killer_process },
        }) } else { v.processes }).insert(prc_ptr, match size {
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
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_return_quota_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_quota_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_quota_post_view(domain_view(u, b), cpu_id)) by {
        reveal(kill_process_quota_post_view); reveal(kill_process_return_quota_step); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b);
        kill_process_step_pre_implies_killer_process_in_domain(u, cpu_id, b);
    };
}

/// Equal views of `b` and the same return of one size of a process kill target's quota, taken by a cpu of `b` in both states,
/// give equal views of `b` afterwards.
pub proof fn kill_process_quota_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    assert(in_domain(old_u, a, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[target.owning_ctn].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a `kill_process_unlock_table` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_process_unlock_table_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let killer = v.threads[killer_ptr];
    let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
    let target = v.processes[prc_ptr];
    DomainView {
        processes: v.processes.insert(prc_ptr, ProcessU {
            pt: Some(PageTableU { lock_state: LockStateU::Unlocked, ..target.pt->Some_0 }),
            it: match target.it { Some(t) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..t }), None => None }, ..target
        }),
        threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::TablesEmptied)), ..v
    }
}

/// The view of `b` after a `kill_process_unlock_table` step on a cpu of `b` is `kill_process_unlock_table_post_view` of its view before.
pub proof fn kill_process_unlock_table_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_unlock_table_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_unlock_table_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_process_unlock_table_post_view(domain_view(u, b), cpu_id)) by { reveal(kill_process_unlock_table_post_view); reveal(kill_process_unlock_table_step); kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); };
}

/// Equal views of `b` and the same unlock of a process kill target's tables, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards.
pub proof fn kill_process_unlock_table_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_unlock_table_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_unlock_table_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessUnlockTable, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessUnlockTable, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessUnlockTable, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_unlock_table_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_unlock_table_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `kill_process_unlock_table_step_lr` preserves isolation.
pub proof fn kill_process_unlock_table_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_process_middle_step_pre(old_u, cpu_id),
        kill_process_reclaim_step_pre(old_u, cpu_id, KillStage::Quota { returned: PageSize::SZ1g }),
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
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let container = old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if container != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[container].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a process kill zombifies its target on a cpu of `b`: the target is a zombie without tables or PCI
/// functions, its PCID returns to its container when it was the sole live holder, and the killer moves to retiring.
#[verifier::opaque]
pub open spec fn kill_process_zombify_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let killer = v.threads[killer_ptr];
    let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
    let target = v.processes[prc_ptr];
    let container = v.containers[target.owning_ctn];
    let sole_holder = view_sole_live_pcid_holder(v, prc_ptr);
    DomainView {
        containers: v.containers.insert(target.owning_ctn, ContainerU {
            free_pcids: if sole_holder { container.free_pcids.push(target.pcid) } else { container.free_pcids }, ..container
        }),
        processes: v.processes.insert(prc_ptr, ProcessU { zombie: true, pt: None, it: None, ..target }),
        pci_attached: v.pci_attached.insert(prc_ptr, Map::empty()),
        threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, prc_ptr, KillStage::Retire)), ..v
    }
}

/// The view of `b` after a zombify step on a cpu of `b` is `kill_process_zombify_post_view` of its view before.
pub proof fn kill_process_zombify_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_zombify_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_zombify_post_view(domain_view(u, b), cpu_id),
{
    kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); process_sole_live_pcid_holder_from_view(u, u, kill_process_target(u, cpu_id), b);
    assert(domain_view(n, b) =~~= kill_process_zombify_post_view(domain_view(u, b), cpu_id)) by { reveal(kill_process_zombify_post_view); reveal(kill_process_zombify_step); };
}

/// Equal views of `b` and the same zombification of a process kill's target, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards.
pub proof fn kill_process_zombify_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_zombify_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_zombify_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessZombify, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessZombify, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessZombify, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_process_zombify_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_zombify_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
    reveal(kill_process_zombify_step); assert(old_u.thrd_mp.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
    let target = old_u.prc_mp[kill_process_target(old_u, cpu_id)];
    kill_process_step_pre_implies_killer_and_target_in_domain(old_u, cpu_id, a);
    assert(!in_domain(old_u, b, target.owning_ctn)) by { assert(!(old_u.ctn_mp[a].subtree_set.contains(target.owning_ctn) && old_u.ctn_mp[b].subtree_set.contains(target.owning_ctn))); };
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_of_one_side_shrunk_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A step that keeps the memory view of `b` and after which every entry of the memory view of `a` is one it had before preserves
/// `memory_iso`.
proof fn memory_view_of_one_side_shrunk_implies_memory_iso_preserved(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        memory_iso(old_u, a, b), memory_view(new_u, b) == memory_view(old_u, b),
        forall|x: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_4k.dom().contains(x)]
            memory_view(new_u, a).pt_4k.dom().contains(x) ==> memory_view(old_u, a).pt_4k.dom().contains(x) && memory_view(old_u, a).pt_4k[x] == memory_view(new_u, a).pt_4k[x],
        forall|x: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).iommu_4k.dom().contains(x)]
            memory_view(new_u, a).iommu_4k.dom().contains(x) ==> memory_view(old_u, a).iommu_4k.dom().contains(x) && memory_view(old_u, a).iommu_4k[x] == memory_view(new_u, a).iommu_4k[x],
        forall|x: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_2m.dom().contains(x)]
            memory_view(new_u, a).pt_2m.dom().contains(x) ==> memory_view(old_u, a).pt_2m.dom().contains(x) && memory_view(old_u, a).pt_2m[x] == memory_view(new_u, a).pt_2m[x],
        forall|x: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_1g.dom().contains(x)]
            memory_view(new_u, a).pt_1g.dom().contains(x) ==> memory_view(old_u, a).pt_1g.dom().contains(x) && memory_view(old_u, a).pt_1g[x] == memory_view(new_u, a).pt_1g[x],
    ensures memory_iso(new_u, a, b),
{ memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b); }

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
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_start_retire_zombie_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_start_retire_zombie_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessZombieRetire, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessZombieRetire, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessZombieRetire, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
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
    reveal(kill_process_start_retire_zombie_step); assert(old_u.thrd_mp.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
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
    kill_process_step_pre_implies_killer_process_in_domain(old_u, cpu_id, a);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let container = old_u.prc_mp[kill_process_target(old_u, cpu_id)].owning_ctn;
    assert(in_domain(old_u, a, container)) by {
        reveal(kernel_u_container_tree_wf);
        if container != owner {
            if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
            assert(old_u.ctn_mp[container].uppertree_seq.contains(a));
        }
    };
}

/// The view of `b` after a process kill on a cpu of `b` retires its target, from its view `v` before and the quotas `choice` leaves
/// to the containers of `b` and to the killer's process.
#[verifier::opaque]
pub open spec fn kill_process_retire_post_view(v: DomainView, cpu_id: CpuId, choice: StepChoice) -> DomainView {
    let killer_ptr = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let killer = v.threads[killer_ptr];
    let prc_ptr = kill_process_record_of(killer.syscall_progress->Some_0).0;
    let target = v.processes[prc_ptr];
    let parent_ptr = target.parent->Some_0;
    let container = v.containers[target.owning_ctn];
    let killer_prc_ptr = v.cpus[cpu_id as int]->Some_0.current_prc->Some_0;
    DomainView {
        containers: v.containers.insert(target.owning_ctn, ContainerU {
            owned_prcs: container.owned_prcs.remove(prc_ptr), quota_4k: choice->KillQuotas_0[target.owning_ctn].0, ..container
        }),
        processes: Map::new(v.processes.dom().remove(prc_ptr), |p: RwLockProcessPtr| {
            let q = if p == killer_prc_ptr { ProcessU { quota_4k: choice->KillQuotas_1.0, ..v.processes[p] } } else { v.processes[p] };
            if target.uppertree_seq.contains(p) {
                ProcessU { children: if p == parent_ptr { q.children.remove_value(prc_ptr) } else { q.children }, subtree_set: q.subtree_set.remove(prc_ptr), ..q }
            } else { q }
        }),
        pci_attached: v.pci_attached.remove(prc_ptr),
        threads: v.threads.insert(killer_ptr, kill_process_killer_moved(killer, parent_ptr, KillStage::Walk)), ..v
    }
}

/// The view of `b` after a process kill on a cpu of `b` retires its target is `kill_process_retire_post_view` of its view before.
pub proof fn kill_process_retire_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_process_middle_step_pre(u, cpu_id), kill_process_retire_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_process_retire_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessRetire, u, n, cpu_id, b)),
{
    kill_process_step_pre_implies_killer_and_target_in_domain(u, cpu_id, b); kill_process_step_pre_implies_killer_process_in_domain(u, cpu_id, b);
    assert(domain_view(n, b) =~~= kill_process_retire_post_view(domain_view(u, b), cpu_id, step_choice(StepLabel::KillProcessRetire, u, n, cpu_id, b))) by {
        reveal(kill_process_retire_post_view); reveal(kill_process_retire_step);
    };
}

/// Equal views of `b` and the same retirement of a process kill's target, taken by a cpu of `b` in both states and leaving the
/// same quotas to the containers of `b` and to the killer's process, give equal views of `b` afterwards.
pub proof fn kill_process_retire_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_middle_step_pre(u1, cpu_id), kill_process_retire_step(u1, n1, cpu_id),
        kill_process_middle_step_pre(u2, cpu_id), kill_process_retire_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessRetire, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessRetire, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessRetire, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    kill_process_equal_views_implies_steps_in_domain(u1, u2, cpu_id, b);
    kill_process_retire_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_process_retire_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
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
    assert(old_u.thrd_mp.dom().contains(kill_killer(old_u, cpu_id))) by { reveal(kill_process_middle_step_pre); };
    assert(forall|p: RwLockProcessPtr| #![trigger new_u.prc_mp[p]] new_u.prc_mp.dom().contains(p) ==> old_u.prc_mp.dom().contains(p)
        && new_u.prc_mp[p].pt == old_u.prc_mp[p].pt && new_u.prc_mp[p].it == old_u.prc_mp[p].it && new_u.prc_mp[p].owning_ctn == old_u.prc_mp[p].owning_ctn)
        by { reveal(kill_process_retire_step); };
    assert(new_u.ctn_mp.dom() == old_u.ctn_mp.dom() && forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp[c]] old_u.ctn_mp.dom().contains(c) ==> new_u.ctn_mp[c].subtree_set == old_u.ctn_mp[c].subtree_set)
        by { reveal(kill_process_retire_step); };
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
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_process_exit_step_pre(u1, cpu_id), kill_process_exit_step(u1, n1, cpu_id),
        kill_process_exit_step_pre(u2, cpu_id), kill_process_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillProcessFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::KillProcessFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillProcessFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let prc_ptr = cpu.current_prc->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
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
    let cpu = u1.cpu_arr[cpu_id as int];
    let process = u1.prc_mp[cpu.current_prc->Some_0];
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& cpu.state is Running ==> v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
        &&& cpu.state is Running ==> v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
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
