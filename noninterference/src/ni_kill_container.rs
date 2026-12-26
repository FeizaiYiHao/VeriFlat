use vstd::prelude::*;
use crate::*;
use veriflat_syscall_kill_process::syscall_kill_container::syscall_kill_container_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn kill_container_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let target = kill_container_target(old_u, cpu_id);
    match label {
        StepLabel::KillContainerRetireRoot => StepChoice::Quotas(
            map![target => (new_u.ctn_mp[target].quota_4k, new_u.ctn_mp[target].quota_2m, new_u.ctn_mp[target].quota_1g)], None),
        StepLabel::KillContainerMovePage { .. } => StepChoice::Pages(old_u.ctn_mp[target].owned_pgs.difference(new_u.ctn_mp[target].owned_pgs)),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn kill_container_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Entering a container kill on a cpu of `a`, which holds itself and its container since the container lock step, locks the
/// running process and thread and marks a child of that container, all of `a`, so it leaves the view of `b` unchanged.
pub proof fn kill_container_enter_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, child_index: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_enter_step_pre(old_u, cpu_id, child_index),
        kill_container_enter_step(old_u, new_u, cpu_id, child_index),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_container_enter_step_pre); reveal(kill_container_enter_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let child = old_u.ctn_mp[owner].children[child_index as int];
    assert(old_u.ctn_mp[a].subtree_set.contains(child)) by {
        reveal(kernel_u_container_tree_wf); broadcast use vstd::seq::Seq::lemma_index_contains;
        assert(old_u.ctn_mp[child].uppertree_seq.contains(owner));
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
    };
}

/// The view of `b` after a container kill entry on a cpu of `b` that marks the child at `child_index` of the cpu's container.
#[verifier::opaque]
spec fn kill_container_enter_post_view(v: DomainView, cpu_id: CpuId, child_index: usize) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let (owner, prc_ptr, thrd_ptr) = (cpu.owning_ctn, cpu.current_prc->Some_0, cpu.current_thrd->Some_0);
    let child = v.containers[owner].children[child_index as int];
    let locked = LockStateU::WriteLocked { writer: cpu_id };
    DomainView {
        containers: v.containers.insert(child, ContainerU { lock_state: locked, being_killed: true, ..v.containers[child] }),
        processes: v.processes.insert(prc_ptr, ProcessU { lock_state: locked, ..v.processes[prc_ptr] }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: locked, syscall_progress: kill_container_progress(child, ContainerKillStage::Walk), ..v.threads[thrd_ptr] }), ..v
    }
}

/// The view of `b` after a container kill entry on a cpu of `b` is `kill_container_enter_post_view` of its view before. The child it
/// marks lies below the cpu's container, so in `b`.
proof fn kill_container_enter_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, child_index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_container_enter_step_pre(u, cpu_id, child_index), kill_container_enter_step(u, n, cpu_id, child_index),
    ensures domain_view(n, b) == kill_container_enter_post_view(domain_view(u, b), cpu_id, child_index),
{
    let owner = u.cpu_arr[cpu_id as int].owning_ctn;
    let child = u.ctn_mp[owner].children[child_index as int];
    assert(in_domain(u, b, child)) by {
        reveal(kill_container_enter_step_pre); reveal(kernel_u_container_tree_wf); reveal(kernel_u_cpu_ownership_wf); broadcast use vstd::seq::Seq::lemma_index_contains;
        assert(u.ctn_mp[child].uppertree_seq.contains(owner));
        if owner != b { assert(u.ctn_mp[owner].uppertree_seq.contains(b)); }
    };
    assert(domain_view(n, b) =~~= kill_container_enter_post_view(domain_view(u, b), cpu_id, child_index)) by {
        reveal(kill_container_enter_post_view); reveal(kill_container_enter_step_pre); reveal(kill_container_enter_step); reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same container kill entry, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards. The child it marks lies below the cpu's container, so in `b`.
pub proof fn kill_container_enter_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    child_index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_enter_step_pre(u1, cpu_id, child_index), kill_container_enter_step(u1, n1, cpu_id, child_index),
        kill_container_enter_step_pre(u2, cpu_id, child_index), kill_container_enter_step(u2, n2, cpu_id, child_index),
        step_choice(StepLabel::KillContainerEnter { child_index }, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerEnter { child_index }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerEnter { child_index }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_container_enter_step_implies_domain_view_is_post_view(u1, n1, cpu_id, child_index, b);
    kill_container_enter_step_implies_domain_view_is_post_view(u2, n2, cpu_id, child_index, b);
}

/// The step of `kill_container_enter_step_lr` preserves isolation.
pub proof fn kill_container_enter_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, child_index: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_enter_step_pre(old_u, cpu_id, child_index),
        kill_container_enter_step(old_u, new_u, cpu_id, child_index),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_enter_step_pre); reveal(kill_container_enter_step); reveal(kernel_u_cpu_ownership_wf);
    assert(new_u.ctn_mp.dom() =~= old_u.ctn_mp.dom());
    assert(forall|c: RwLockContainerPtr| #![trigger new_u.ctn_mp[c]] new_u.ctn_mp[c].subtree_set == old_u.ctn_mp[c].subtree_set);
    assert(new_u.thrd_mp.dom() =~= old_u.thrd_mp.dom());
    assert(forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]]
        new_u.thrd_mp[t].owning_ctn == old_u.thrd_mp[t].owning_ctn && new_u.thrd_mp[t].state == old_u.thrd_mp[t].state);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Descending from the target of a container kill on a cpu of `a`, which lies in `a`, marks a child of the target, so
/// it leaves the view of `b` unchanged.
pub proof fn kill_container_mark_child_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_mark_child_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_mark_child_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(old_u, cpu_id);
    let child = old_u.ctn_mp[target].children[0];
    assert(old_u.ctn_mp[a].subtree_set.contains(child)) by {
        reveal(kernel_u_container_tree_wf); broadcast use vstd::seq::Seq::lemma_index_contains;
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
        assert(old_u.ctn_mp[target].uppertree_seq.contains(a));
        assert(old_u.ctn_mp[child].uppertree_seq.contains(target));
    };
}

/// Equal views of `b` and the same descent of a container kill, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards. The target lies below the cpu's container, so its first child lies in `b`.
pub proof fn kill_container_mark_child_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_middle_step_pre(u1, cpu_id), kill_container_mark_child_step(u1, n1, cpu_id),
        kill_container_middle_step_pre(u2, cpu_id), kill_container_mark_child_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillContainerMarkChild, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerMarkChild, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerMarkChild, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let target = v.threads[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
        let child = v.containers[target].children[0];
        DomainView {
            containers: v.containers.insert(child, ContainerU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..v.containers[child] }),
            threads: v.threads.insert(killer, ThreadU { syscall_progress: kill_container_progress(child, ContainerKillStage::Walk), ..v.threads[killer] }), ..v
        }
    };
    let owner = u1.cpu_arr[cpu_id as int].owning_ctn;
    let killer = u1.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let target = u1.thrd_mp[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u1, b).threads.dom().contains(killer)) by { reveal(kill_container_middle_step_pre); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(u2, b).threads.dom().contains(killer) && domain_view(u2, b).threads[killer] == u1.thrd_mp[killer]);
    assert(u2.thrd_mp[killer] == u1.thrd_mp[killer]);
    assert(u1.ctn_mp[target].uppertree_seq.contains(b) && u2.ctn_mp[target].uppertree_seq.contains(b)) by {
        reveal(kill_container_middle_step_pre); reveal(kernel_u_container_tree_wf); reveal(kernel_u_cpu_ownership_wf);
        if owner != b { assert(u1.ctn_mp[owner].uppertree_seq.contains(b) && u2.ctn_mp[owner].uppertree_seq.contains(b)); }
    };
    let child = u1.ctn_mp[target].children[0];
    assert(domain_view(u1, b).containers.dom().contains(target)) by { reveal(kill_container_middle_step_pre); reveal(kernel_u_container_tree_wf); };
    assert(domain_view(u2, b).containers.dom().contains(target) && domain_view(u2, b).containers[target] == u1.ctn_mp[target]);
    assert(u2.ctn_mp[target] == u1.ctn_mp[target]);
    assert(in_domain(u1, b, child) && in_domain(u2, b, child)) by {
        reveal(kill_container_middle_step_pre); reveal(kill_container_mark_child_step); reveal(kernel_u_container_tree_wf); broadcast use vstd::seq::Seq::lemma_index_contains;
        assert(u1.ctn_mp[child].uppertree_seq.contains(target) && u2.ctn_mp[child].uppertree_seq.contains(target));
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kill_container_middle_step_pre); reveal(kill_container_mark_child_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kill_container_middle_step_pre); reveal(kill_container_mark_child_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `kill_container_mark_child_step_lr` preserves isolation.
pub proof fn kill_container_mark_child_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_mark_child_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_mark_child_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Marking the root process of the target of a container kill on a cpu of `a`, which lies in `a`, marks a process the
/// target owns, so it leaves the view of `b` unchanged.
pub proof fn kill_container_mark_root_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_mark_root_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_mark_root_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(old_u, cpu_id);
    let root = old_u.ctn_mp[target].root_prc;
    assert(old_u.ctn_mp[a].subtree_set.contains(target)) by {
        reveal(kernel_u_container_tree_wf);
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
        assert(old_u.ctn_mp[target].uppertree_seq.contains(a));
    };
    assert(old_u.ctn_mp[target].owned_prcs.contains(root)) by { reveal(kernel_u_container_root_process_wf); };
    assert(old_u.prc_mp[root].owning_ctn == target) by { reveal(kernel_u_process_ownership_wf); };
}

/// Equal views of `b` and the same root-process marking of a container kill, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards. The target lies in `b`, so its root process does.
pub proof fn kill_container_mark_root_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_middle_step_pre(u1, cpu_id), kill_container_mark_root_step(u1, n1, cpu_id),
        kill_container_middle_step_pre(u2, cpu_id), kill_container_mark_root_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillContainerMarkRoot, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerMarkRoot, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerMarkRoot, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let target = v.threads[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
        let root = v.containers[target].root_prc;
        DomainView {
            processes: v.processes.insert(root, ProcessU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..v.processes[root] }),
            threads: v.threads.insert(killer, ThreadU {
                syscall_progress: kill_container_progress(target, ContainerKillStage::Process { prc_ptr: root, stage: KillStage::Walk }), ..v.threads[killer]
            }), ..v
        }
    };
    let owner = u1.cpu_arr[cpu_id as int].owning_ctn;
    let killer = u1.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let target = u1.thrd_mp[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u1, b).threads.dom().contains(killer)) by { reveal(kill_container_middle_step_pre); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(u2, b).threads.dom().contains(killer) && domain_view(u2, b).threads[killer] == u1.thrd_mp[killer]);
    assert(u2.thrd_mp[killer] == u1.thrd_mp[killer]);
    assert(u1.ctn_mp[target].uppertree_seq.contains(b) && u2.ctn_mp[target].uppertree_seq.contains(b)) by {
        reveal(kill_container_middle_step_pre); reveal(kernel_u_container_tree_wf); reveal(kernel_u_cpu_ownership_wf);
        if owner != b { assert(u1.ctn_mp[owner].uppertree_seq.contains(b) && u2.ctn_mp[owner].uppertree_seq.contains(b)); }
    };
    let root = u1.ctn_mp[target].root_prc;
    assert(domain_view(u1, b).containers.dom().contains(target)) by { reveal(kill_container_middle_step_pre); reveal(kernel_u_container_tree_wf); };
    assert(domain_view(u2, b).containers.dom().contains(target) && domain_view(u2, b).containers[target] == u1.ctn_mp[target]);
    assert(u2.ctn_mp[target] == u1.ctn_mp[target]);
    assert(u1.prc_mp[root].owning_ctn == target && u2.prc_mp[root].owning_ctn == target) by {
        reveal(kill_container_middle_step_pre); reveal(kill_container_mark_root_step); reveal(kernel_u_container_root_process_wf); reveal(kernel_u_process_ownership_wf);
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kill_container_middle_step_pre); reveal(kill_container_mark_root_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kill_container_middle_step_pre); reveal(kill_container_mark_root_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    };
}

/// The step of `kill_container_mark_root_step_lr` preserves isolation.
pub proof fn kill_container_mark_root_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_mark_root_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_mark_root_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Retiring the empty zombie root process of the target of a container kill on a cpu of `a`, which lies in `a`, removes a
/// process of the target and changes only the target, so it leaves the view of `b` unchanged.
pub proof fn kill_container_retire_root_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_retire_root_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_retire_root_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(old_u, cpu_id);
    assert(old_u.ctn_mp[a].subtree_set.contains(target)) by {
        reveal(kernel_u_container_tree_wf);
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
        assert(old_u.ctn_mp[target].uppertree_seq.contains(a));
    };
}

/// Equal views of `b` and the same root-process retirement of a container kill, taken by a cpu of `b` in both states and
/// leaving the target the same quota, give equal views of `b` afterwards.
pub proof fn kill_container_retire_root_steps_from_equal_views_and_quotas_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_middle_step_pre(u1, cpu_id), kill_container_retire_root_step(u1, n1, cpu_id),
        kill_container_middle_step_pre(u2, cpu_id), kill_container_retire_root_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillContainerRetireRoot, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerRetireRoot, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerRetireRoot, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let killer = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let target = v.threads[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
        let prc_ptr = v.threads[killer].syscall_progress->Some_0->KillContainer_stage->Process_prc_ptr;
        let container = v.containers[target];
        DomainView {
            containers: v.containers.insert(target, ContainerU {
                zombie: false, owned_prcs: container.owned_prcs.remove(prc_ptr), quota_4k: choice->Quotas_0[target].0, ..container
            }),
            processes: v.processes.remove(prc_ptr),
            pci_attached: v.pci_attached.remove(prc_ptr),
            threads: v.threads.insert(killer, ThreadU { syscall_progress: kill_container_progress(target, ContainerKillStage::Walk), ..v.threads[killer] }), ..v
        }
    };
    let owner = u1.cpu_arr[cpu_id as int].owning_ctn;
    let killer = u1.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let target = u1.thrd_mp[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u1, b).threads.dom().contains(killer)) by { reveal(kill_container_middle_step_pre); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(u2, b).threads.dom().contains(killer) && domain_view(u2, b).threads[killer] == u1.thrd_mp[killer]);
    assert(u1.ctn_mp[target].uppertree_seq.contains(b) && u2.ctn_mp[target].uppertree_seq.contains(b)) by {
        reveal(kill_container_middle_step_pre); reveal(kernel_u_container_tree_wf); reveal(kernel_u_cpu_ownership_wf);
        if owner != b { assert(u1.ctn_mp[owner].uppertree_seq.contains(b) && u2.ctn_mp[owner].uppertree_seq.contains(b)); }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::KillContainerRetireRoot, u1, n1, cpu_id, b))) by {
        reveal(kill_container_middle_step_pre); reveal(kill_container_retire_root_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::KillContainerRetireRoot, u2, n2, cpu_id, b))) by {
        reveal(kill_container_middle_step_pre); reveal(kill_container_retire_root_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    };
}

/// The step of `kill_container_retire_root_step_lr` preserves isolation.
pub proof fn kill_container_retire_root_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_retire_root_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_retire_root_step); reveal(kernel_u_cpu_ownership_wf);
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Marking the cpu set of the target of a container kill on a cpu of `a`, which lies in `a`, changes only the target, so
/// it leaves the view of `b` unchanged.
pub proof fn kill_container_cpus_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_mark_cpu_set_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_mark_cpu_set_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(old_u, cpu_id);
    assert(old_u.ctn_mp[a].subtree_set.contains(target)) by {
        reveal(kernel_u_container_tree_wf);
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
        assert(old_u.ctn_mp[target].uppertree_seq.contains(a));
    };
}

/// Equal views of `b` and the same cpu-set marking of a container kill, taken by a cpu of `b` in both states, give equal views
/// of `b` afterwards.
pub proof fn kill_container_cpus_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_middle_step_pre(u1, cpu_id), kill_container_mark_cpu_set_step(u1, n1, cpu_id),
        kill_container_middle_step_pre(u2, cpu_id), kill_container_mark_cpu_set_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillContainerCpus, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerCpus, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerCpus, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let target = v.threads[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
        DomainView {
            containers: v.containers.insert(target, ContainerU { cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id }, cpu_set_killed: true, ..v.containers[target] }),
            threads: v.threads.insert(killer, ThreadU { syscall_progress: kill_container_progress(target, ContainerKillStage::Cpus), ..v.threads[killer] }), ..v
        }
    };
    let owner = u1.cpu_arr[cpu_id as int].owning_ctn;
    let killer = u1.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let target = u1.thrd_mp[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u1, b).threads.dom().contains(killer)) by { reveal(kill_container_middle_step_pre); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(u2, b).threads.dom().contains(killer) && domain_view(u2, b).threads[killer] == u1.thrd_mp[killer]);
    assert(u2.thrd_mp[killer] == u1.thrd_mp[killer]);
    assert(u1.ctn_mp[target].uppertree_seq.contains(b) && u2.ctn_mp[target].uppertree_seq.contains(b)) by {
        reveal(kill_container_middle_step_pre); reveal(kernel_u_container_tree_wf); reveal(kernel_u_cpu_ownership_wf);
        if owner != b { assert(u1.ctn_mp[owner].uppertree_seq.contains(b) && u2.ctn_mp[owner].uppertree_seq.contains(b)); }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by {
        reveal(kill_container_middle_step_pre); reveal(kill_container_mark_cpu_set_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by {
        reveal(kill_container_middle_step_pre); reveal(kill_container_mark_cpu_set_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    };
}

/// The step of `kill_container_cpus_step_lr` preserves isolation.
pub proof fn kill_container_cpus_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_mark_cpu_set_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_mark_cpu_set_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Moving a cpu of the target of a container kill on a cpu of `a`, which lies in `a`, to the killer's container moves it
/// within `a`, so it leaves the view of `b` unchanged.
pub proof fn kill_container_move_cpu_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_move_cpu_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_move_cpu_step); reveal(kernel_u_cpu_ownership_wf);
    broadcast use vstd::set_lib::range_set_properties;
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(old_u, cpu_id);
    let moved = Set::range(0usize, NUM_CPUS).filter(|i: CpuId| old_u.cpu_arr[i as int] != new_u.cpu_arr[i as int]);
    assert(old_u.ctn_mp[a].subtree_set.contains(target)) by {
        reveal(kernel_u_container_tree_wf);
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
        assert(old_u.ctn_mp[target].uppertree_seq.contains(a));
    };
    assert(!in_domain(old_u, b, target) && !in_domain(old_u, b, owner) && new_u.ctn_mp[b] == old_u.ctn_mp[b]);
    assert forall|i: int| #![trigger new_u.cpu_arr[i]] 0 <= i < NUM_CPUS implies
        domain_view(new_u, b).cpus[i] == domain_view(old_u, b).cpus[i] by { if !moved.contains(i as CpuId) { assert(Set::range(0usize, NUM_CPUS).contains(i as CpuId)); } };
}

/// Cpu `j` is the lowest-numbered cpu among `cpus` that `target` owns.
#[verifier::opaque]
pub open spec fn kill_container_lowest_cpu_of(cpus: Seq<Option<CpuU>>, target: RwLockContainerPtr, j: int) -> bool {
    &&& cpus[j] is Some && cpus[j]->Some_0.owning_ctn == target
    &&& forall|k: int| #![trigger cpus[k]] 0 <= k < j ==> !(cpus[k] is Some && cpus[k]->Some_0.owning_ctn == target)
}

/// The view of `b` after a container kill on a cpu of `b` moves a cpu of its target: the lowest-numbered cpu of the target,
/// which the view of `b` holds, moves to the killer's container, and the target drops its offline request for it.
#[verifier::opaque]
pub open spec fn kill_container_move_cpu_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let target = v.threads[cpu.current_thrd->Some_0].syscall_progress->Some_0->KillContainer_ctn_ptr;
    let container = v.containers[target];
    DomainView {
        cpus: Seq::new(NUM_CPUS as nat, |j: int|
            if kill_container_lowest_cpu_of(v.cpus, target, j) {
                Some(CpuU { owning_ctn: cpu.owning_ctn, ..v.cpus[j]->Some_0 })
            } else { v.cpus[j] }),
        containers: v.containers.insert(target, ContainerU {
            cpu_offline_requests: Seq::new(NUM_CPUS as nat, |j: int| container.cpu_offline_requests[j] && !kill_container_lowest_cpu_of(v.cpus, target, j)), ..container
        }),
        ..v
    }
}

/// The view of `b` after a container kill moves a cpu, on a cpu of `b`, is `kill_container_move_cpu_post_view` of its view before.
pub proof fn kill_container_move_cpu_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_container_middle_step_pre(u, cpu_id), kill_container_move_cpu_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_container_move_cpu_post_view(domain_view(u, b), cpu_id),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_move_cpu_step); reveal(kernel_u_cpu_ownership_wf);
    broadcast use vstd::set_lib::range_set_properties;
    let owner = u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(u, cpu_id);
    let moved = Set::range(0usize, NUM_CPUS).filter(|i: CpuId| u.cpu_arr[i as int] != n.cpu_arr[i as int]);
    let v = domain_view(u, b);
    assert(u.ctn_mp[target].uppertree_seq.contains(b) && in_domain(u, b, target)) by {
        reveal(kernel_u_container_tree_wf);
        if owner != b { assert(u.ctn_mp[owner].uppertree_seq.contains(b)); }
    };
    assert forall|j: int| #![trigger moved.contains(j as CpuId)] #![trigger kill_container_lowest_cpu_of(v.cpus, target, j)]
        0 <= j < NUM_CPUS implies moved.contains(j as CpuId) == kill_container_lowest_cpu_of(v.cpus, target, j) by {
        reveal(kill_container_lowest_cpu_of);
        if !moved.contains(j as CpuId) && kill_container_lowest_cpu_of(v.cpus, target, j) {
            assert forall|i: CpuId| !moved.contains(i) by {
                if moved.contains(i) && (i as int) < j { assert(v.cpus[i as int] is Some); }
                if moved.contains(i) && (i as int) > j { assert(u.cpu_arr[j].owning_ctn == target); }
            };
            assert(moved =~= Set::empty());
        }
    };
    assert(n.ctn_mp[target].cpu_offline_requests
        =~= Seq::new(NUM_CPUS as nat, |j: int| u.ctn_mp[target].cpu_offline_requests[j] && !kill_container_lowest_cpu_of(v.cpus, target, j)));
    assert(domain_view(n, b) =~~= kill_container_move_cpu_post_view(v, cpu_id)) by { reveal(kill_container_move_cpu_post_view); };
}

/// Equal views of `b` and the same cpu move of a container kill, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards: the moved cpu is the lowest-numbered cpu of the target, which the view of `b` fixes.
pub proof fn kill_container_move_cpu_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_middle_step_pre(u1, cpu_id), kill_container_move_cpu_step(u1, n1, cpu_id),
        kill_container_middle_step_pre(u2, cpu_id), kill_container_move_cpu_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillContainerMoveCpu, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerMoveCpu, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerMoveCpu, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_container_move_cpu_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_container_move_cpu_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `kill_container_move_cpu_step_lr` preserves isolation.
pub proof fn kill_container_move_cpu_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_move_cpu_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_move_cpu_step);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Moving on to the free pages of a container kill on a cpu of `a` changes only the killer, a thread of `a`.
pub proof fn kill_container_pages_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_start_pages_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kill_container_middle_step_pre); reveal(kill_container_start_pages_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same move of a container kill on to the free pages, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn kill_container_pages_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_middle_step_pre(u1, cpu_id), kill_container_start_pages_step(u1, n1, cpu_id),
        kill_container_middle_step_pre(u2, cpu_id), kill_container_start_pages_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillContainerPages, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerPages, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerPages, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let target = v.threads[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
        DomainView { threads: v.threads.insert(killer, ThreadU { syscall_progress: kill_container_progress(target, ContainerKillStage::Pages), ..v.threads[killer] }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kill_container_middle_step_pre); reveal(kill_container_start_pages_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kill_container_middle_step_pre); reveal(kill_container_start_pages_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `kill_container_pages_step_lr` preserves isolation.
pub proof fn kill_container_pages_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_start_pages_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_start_pages_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Moving a free page of the target of a container kill on a cpu of `a`, which lies in `a`, to the killer's container
/// moves pages and quota within `a`, so it leaves the view of `b` unchanged.
pub proof fn kill_container_move_page_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, size: PageSize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_move_page_step(old_u, new_u, cpu_id, size),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_move_page_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(old_u, cpu_id);
    assert(old_u.ctn_mp[a].subtree_set.contains(target)) by {
        reveal(kernel_u_container_tree_wf);
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
        assert(old_u.ctn_mp[target].uppertree_seq.contains(a));
    };
}

/// Equal views of `b` and the same free-page move of a container kill, taken by a cpu of `b` in both states and moving the same
/// The view of `b` after a container kill page move on a cpu of `b` that moves the pages of `choice`.
#[verifier::opaque]
spec fn kill_container_move_page_post_view(v: DomainView, cpu_id: CpuId, size: PageSize, choice: StepChoice) -> DomainView {
    let owner_ptr = v.cpus[cpu_id as int]->Some_0.owning_ctn;
    let killer = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
    let target_ptr = v.threads[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
    let (target, owner, moved) = (v.containers[target_ptr], v.containers[owner_ptr], choice->Pages_0);
    let kept = target.owned_pgs.difference(moved);
    let gained = owner.owned_pgs.union(moved);
    DomainView {
        containers: v.containers.insert(target_ptr, match size {
            PageSize::SZ4k => ContainerU { owned_pgs: kept, quota_4k: (target.quota_4k - 1) as usize, ..target },
            PageSize::SZ2m => ContainerU { owned_pgs: kept, quota_2m: (target.quota_2m - 1) as usize, ..target },
            PageSize::SZ1g => ContainerU { owned_pgs: kept, quota_1g: (target.quota_1g - 1) as usize, ..target },
        }).insert(owner_ptr, match size {
            PageSize::SZ4k => ContainerU { owned_pgs: gained, quota_4k: (owner.quota_4k + 1) as usize, ..owner },
            PageSize::SZ2m => ContainerU { owned_pgs: gained, quota_2m: (owner.quota_2m + 1) as usize, ..owner },
            PageSize::SZ1g => ContainerU { owned_pgs: gained, quota_1g: (owner.quota_1g + 1) as usize, ..owner },
        }), ..v
    }
}

/// The view of `b` after a container kill page move on a cpu of `b` is `kill_container_move_page_post_view` of its view before. The
/// target container lies below the cpu's container, so in `b`.
proof fn kill_container_move_page_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, size: PageSize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_container_middle_step_pre(u, cpu_id), kill_container_move_page_step(u, n, cpu_id, size),
    ensures domain_view(n, b) == kill_container_move_page_post_view(domain_view(u, b), cpu_id, size, step_choice(StepLabel::KillContainerMovePage { size }, u, n, cpu_id, b)),
{
    let owner = u.cpu_arr[cpu_id as int].owning_ctn;
    let killer = u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let target = u.thrd_mp[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
    let moved = step_choice(StepLabel::KillContainerMovePage { size }, u, n, cpu_id, b)->Pages_0;
    assert(domain_view(u, b).containers.dom().contains(b));
    assert(domain_view(u, b).threads.dom().contains(killer)) by { reveal(kill_container_middle_step_pre); reveal(kernel_u_cpu_ownership_wf); };
    assert(u.ctn_mp[target].uppertree_seq.contains(b)) by {
        reveal(kill_container_middle_step_pre); reveal(kernel_u_container_tree_wf); reveal(kernel_u_cpu_ownership_wf);
        if owner != b { assert(u.ctn_mp[owner].uppertree_seq.contains(b)); }
    };
    assert(n.ctn_mp[target].owned_pgs =~= u.ctn_mp[target].owned_pgs.difference(moved)) by { reveal(kill_container_move_page_step); };
    assert(domain_view(n, b) =~~= kill_container_move_page_post_view(domain_view(u, b), cpu_id, size, step_choice(StepLabel::KillContainerMovePage { size }, u, n, cpu_id, b))) by {
        reveal(kill_container_move_page_post_view); reveal(kill_container_middle_step_pre); reveal(kill_container_move_page_step); reveal(kernel_u_cpu_ownership_wf);
        reveal(kernel_u_container_tree_wf);
    };
}

/// pages, give equal views of `b` afterwards. The target lies below the killer's container, so in `b`.
pub proof fn kill_container_move_page_steps_from_equal_views_and_pages_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, size: PageSize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_middle_step_pre(u1, cpu_id), kill_container_move_page_step(u1, n1, cpu_id, size),
        kill_container_middle_step_pre(u2, cpu_id), kill_container_move_page_step(u2, n2, cpu_id, size),
        step_choice(StepLabel::KillContainerMovePage { size }, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerMovePage { size }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerMovePage { size }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_container_move_page_step_implies_domain_view_is_post_view(u1, n1, cpu_id, size, b);
    kill_container_move_page_step_implies_domain_view_is_post_view(u2, n2, cpu_id, size, b);
}

/// The step of `kill_container_move_page_step_lr` preserves isolation.
pub proof fn kill_container_move_page_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, size: PageSize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_move_page_step(old_u, new_u, cpu_id, size),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_move_page_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Starting to retire the target of a container kill on a cpu of `a` changes only the killer, a thread of `a`.
pub proof fn kill_container_retire_stage_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_start_retire_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kill_container_middle_step_pre); reveal(kill_container_start_retire_step); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same start of the retirement of a container kill, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn kill_container_retire_stage_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_middle_step_pre(u1, cpu_id), kill_container_start_retire_step(u1, n1, cpu_id),
        kill_container_middle_step_pre(u2, cpu_id), kill_container_start_retire_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillContainerRetireStage, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerRetireStage, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerRetireStage, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let killer = v.cpus[cpu_id as int]->Some_0.current_thrd->Some_0;
        let target = v.threads[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
        DomainView { threads: v.threads.insert(killer, ThreadU { syscall_progress: kill_container_progress(target, ContainerKillStage::Retire), ..v.threads[killer] }), ..v }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kill_container_middle_step_pre); reveal(kill_container_start_retire_step); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kill_container_middle_step_pre); reveal(kill_container_start_retire_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `kill_container_retire_stage_step_lr` preserves isolation.
pub proof fn kill_container_retire_stage_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_start_retire_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_start_retire_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// Retiring the empty target of a container kill on a cpu of `a`, which lies in `a`, removes it from its ancestors, none
/// of which is `b` or below it, and hands its pages to the killer's container, so it leaves the view of `b` unchanged.
pub proof fn kill_container_retire_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_retire_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_retire_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(old_u, cpu_id);
    let parent = old_u.ctn_mp[target].parent->Some_0;
    assert(old_u.ctn_mp[a].subtree_set.contains(target)) by {
        reveal(kernel_u_container_tree_wf);
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
        assert(old_u.ctn_mp[target].uppertree_seq.contains(a));
    };
    assert forall|c: RwLockContainerPtr| #![trigger old_u.ctn_mp[target].uppertree_seq.contains(c)]
        old_u.ctn_mp[target].uppertree_seq.contains(c) implies !in_domain(old_u, b, c) by {
        reveal(kernel_u_container_tree_wf);
        if in_domain(old_u, b, c) {
            if c != b { assert(old_u.ctn_mp[c].uppertree_seq.contains(b)); }
            assert(old_u.ctn_mp[target].uppertree_seq.contains(b));
            assert(old_u.ctn_mp[b].subtree_set.contains(target));
        }
    };
    assert(old_u.ctn_mp[target].uppertree_seq.contains(parent)) by { reveal(kernel_u_container_tree_wf); };
    assert(!in_domain(old_u, b, target) && !in_domain(old_u, b, owner) && !in_domain(old_u, b, parent) && new_u.ctn_mp[b] == old_u.ctn_mp[b]);
}

/// The view of `b` after a container kill on a cpu of `b` retires its target: the target leaves the view with everything it
/// owns, its parent drops it as a child, its ancestors drop it from their subtrees, and the killer's container takes its pages
/// and gains five 4K and two 2M quota.
#[verifier::opaque]
pub open spec fn kill_container_retire_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let killer = cpu.current_thrd->Some_0;
    let target_ptr = v.threads[killer].syscall_progress->Some_0->KillContainer_ctn_ptr;
    let target = v.containers[target_ptr];
    let (parent_ptr, owner_ptr) = (target.parent->Some_0, cpu.owning_ctn);
    let threads = v.threads.dom().filter(|t: RwLockThreadPtr| v.threads[t].owning_ctn != target_ptr);
    let processes = v.processes.dom().filter(|p: RwLockProcessPtr| v.processes[p].owning_ctn != target_ptr);
    DomainView {
        containers: Map::new(v.containers.dom().remove(target_ptr), |c: RwLockContainerPtr| {
            let container = v.containers[c];
            ContainerU {
                children: if c == parent_ptr { container.children.remove_value(target_ptr) } else { container.children },
                subtree_set: if target.uppertree_seq.contains(c) { container.subtree_set.remove(target_ptr) } else { container.subtree_set },
                owned_pgs: if c == owner_ptr { container.owned_pgs.union(target.owned_pgs) } else { container.owned_pgs },
                quota_4k: if c == owner_ptr { (container.quota_4k + 5) as usize } else { container.quota_4k },
                quota_2m: if c == owner_ptr { (container.quota_2m + 2) as usize } else { container.quota_2m },
                ..container
            }
        }),
        processes: Map::new(processes, |p: RwLockProcessPtr| v.processes[p]),
        pci_attached: Map::new(processes, |p: RwLockProcessPtr| v.pci_attached[p]),
        threads: Map::new(threads, |t: RwLockThreadPtr|
            if t == killer { ThreadU { syscall_progress: kill_container_progress(parent_ptr, ContainerKillStage::Walk), ..v.threads[killer] } } else { v.threads[t] }),
        endpoints: Map::new(v.endpoints.dom().filter(|e: RwLockEndpointPtr| v.endpoints[e].owning_ctn != target_ptr), |e: RwLockEndpointPtr| v.endpoints[e]),
        held_endpoints: Map::new(threads, |t: RwLockThreadPtr| v.held_endpoints[t]),
        cpus: Seq::new(NUM_CPUS as nat, |i: int| if v.cpus[i] is Some && v.cpus[i]->Some_0.owning_ctn == target_ptr { None } else { v.cpus[i] }),
        ..v
    }
}

/// The view of `b` after a container kill retires its target, on a cpu of `b`, is `kill_container_retire_post_view` of its view
/// before.
pub proof fn kill_container_retire_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_container_middle_step_pre(u, cpu_id), kill_container_retire_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_container_retire_post_view(domain_view(u, b), cpu_id),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_retire_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(u, cpu_id);
    assert(u.ctn_mp[target].uppertree_seq.contains(b) && in_domain(u, b, target)) by {
        reveal(kernel_u_container_tree_wf);
        if owner != b { assert(u.ctn_mp[owner].uppertree_seq.contains(b)); }
    };
    assert(target != b) by { reveal(kernel_u_container_depth_wf); };
    assert(domain_view(n, b) =~~= kill_container_retire_post_view(domain_view(u, b), cpu_id)) by { reveal(kill_container_retire_post_view); };
}

/// Equal views of `b` and the same retirement of a container kill's target, taken by a cpu of `b` in both states, give equal
/// views of `b` afterwards.
pub proof fn kill_container_retire_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_middle_step_pre(u1, cpu_id), kill_container_retire_step(u1, n1, cpu_id),
        kill_container_middle_step_pre(u2, cpu_id), kill_container_retire_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillContainerRetire, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerRetire, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerRetire, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_container_retire_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_container_retire_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `kill_container_retire_step_lr` preserves isolation: it removes the target, which is neither `a` nor `b`,
/// and shrinks every subtree.
pub proof fn kill_container_retire_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_middle_step_pre(old_u, cpu_id),
        kill_container_retire_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_retire_step); reveal(kernel_u_cpu_ownership_wf);
    let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
    let target = kill_container_target(old_u, cpu_id);
    assert(old_u.ctn_mp[a].subtree_set.contains(target)) by {
        reveal(kernel_u_container_tree_wf);
        if owner != a { assert(old_u.ctn_mp[owner].uppertree_seq.contains(a)); }
        assert(old_u.ctn_mp[target].uppertree_seq.contains(a));
    };
    assert(target != a && target != b) by { reveal(kernel_u_container_tree_wf); reveal(kernel_u_container_depth_wf); };
    assert forall|r: RwLockContainerPtr, c: RwLockContainerPtr| #![trigger new_u.ctn_mp[r].subtree_set.contains(c)]
        new_u.ctn_mp.dom().contains(r) && new_u.ctn_mp[r].subtree_set.contains(c) implies old_u.ctn_mp[r].subtree_set.contains(c) by {};
    memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}

/// Finishing a container kill on a cpu of `a` unlocks the cpu, its container, the running process and thread, all of
/// `a`, so it leaves the view of `b` unchanged.
pub proof fn kill_container_finish_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_exit_step_pre(old_u, cpu_id),
        kill_container_exit_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kill_container_exit_step_pre); reveal(kill_container_exit_step); reveal(kernel_u_cpu_ownership_wf); }

/// The view of `b` after a `kill_container_finish` step on a cpu of `b`.
#[verifier::opaque]
pub open spec fn kill_container_finish_post_view(v: DomainView, cpu_id: CpuId) -> DomainView {
    let cpu = v.cpus[cpu_id as int]->Some_0;
    let (owner, prc_ptr, thrd_ptr) = (cpu.owning_ctn, cpu.current_prc->Some_0, cpu.current_thrd->Some_0);
    DomainView {
        cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
        containers: v.containers.insert(owner, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..v.containers[owner] }),
        processes: v.processes.insert(prc_ptr, ProcessU { lock_state: LockStateU::Unlocked, ..v.processes[prc_ptr] }),
        threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..v.threads[thrd_ptr] }), ..v
    }
}

/// The view of `b` after a `kill_container_finish` step on a cpu of `b` is `kill_container_finish_post_view` of its view before.
pub proof fn kill_container_finish_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.ctn_mp.dom().contains(b), steps_in_domain(u, cpu_id, b),
        kill_container_exit_step_pre(u, cpu_id), kill_container_exit_step(u, n, cpu_id),
    ensures domain_view(n, b) == kill_container_finish_post_view(domain_view(u, b), cpu_id),
{
    assert(domain_view(n, b) =~~= kill_container_finish_post_view(domain_view(u, b), cpu_id)) by { reveal(kill_container_finish_post_view); reveal(kill_container_exit_step_pre); reveal(kill_container_exit_step); reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same container kill finish, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn kill_container_finish_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        kill_container_exit_step_pre(u1, cpu_id), kill_container_exit_step(u1, n1, cpu_id),
        kill_container_exit_step_pre(u2, cpu_id), kill_container_exit_step(u2, n2, cpu_id),
        step_choice(StepLabel::KillContainerFinish, u1, n1, cpu_id, b) == step_choice(StepLabel::KillContainerFinish, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::KillContainerFinish, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    kill_container_finish_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    kill_container_finish_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `kill_container_finish_step_lr` preserves isolation.
pub proof fn kill_container_finish_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        kill_container_exit_step_pre(old_u, cpu_id),
        kill_container_exit_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(kill_container_exit_step_pre); reveal(kill_container_exit_step); reveal(kernel_u_cpu_ownership_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The container kill result of a cpu of `b`, decided on the entry state `u1` and the state `m1` its second section starts from,
/// reads only the view of `b` in both: the cpu, its container with the running process and thread, and the child container at
/// `child_index`, which lies in `b`. A cpu not Running at entry returns CpuIdle in both runs.
pub proof fn kill_container_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, child_index: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1),
        u1.ctn_mp.dom().contains(b), m1.ctn_mp.dom().contains(b),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
            &&& m1.cpu_arr[cpu_id as int].current_thrd == u1.cpu_arr[cpu_id as int].current_thrd
        },
        domain_view(u1, b) =~~= domain_view(u2, b),
        domain_view(m1, b) =~~= domain_view(m2, b),
    ensures kill_container_syscall_result(u1, m1, cpu_id, child_index) == kill_container_syscall_result(u2, m2, cpu_id, child_index),
{
    let cpu = u1.cpu_arr[cpu_id as int];
    assert(domain_view(u1, b).cpus[cpu_id as int] == Some(cpu)) by { reveal(kernel_u_cpu_ownership_wf); };
    if cpu.state is Running {
        let children = m1.ctn_mp[cpu.owning_ctn].children;
        assert({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let w1 = domain_view(m1, b);
            let w2 = domain_view(m2, b);
            &&& v1.containers.dom().contains(cpu.owning_ctn) && v1.containers[cpu.owning_ctn] == v2.containers[cpu.owning_ctn]
            &&& v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
            &&& w1.containers.dom().contains(cpu.owning_ctn) && w1.containers[cpu.owning_ctn] == w2.containers[cpu.owning_ctn]
            &&& w1.processes.dom().contains(cpu.current_prc->Some_0) && w1.processes[cpu.current_prc->Some_0] == w2.processes[cpu.current_prc->Some_0]
            &&& w1.threads.dom().contains(cpu.current_thrd->Some_0) && w1.threads[cpu.current_thrd->Some_0] == w2.threads[cpu.current_thrd->Some_0]
        }) by { reveal(kernel_u_cpu_ownership_wf); };
        if child_index < children.len() {
            let child = children[child_index as int];
            assert(domain_view(m1, b).containers.dom().contains(child)) by {
                reveal(kernel_u_container_tree_wf); reveal(kernel_u_cpu_ownership_wf); broadcast use vstd::seq::Seq::lemma_index_contains;
                assert(m1.ctn_mp[child].uppertree_seq.contains(cpu.owning_ctn));
                if cpu.owning_ctn != b { assert(m1.ctn_mp[cpu.owning_ctn].uppertree_seq.contains(b)); }
            };
            assert(domain_view(m1, b).containers[child] == domain_view(m2, b).containers[child]);
        }
    }
}
} // verus!
