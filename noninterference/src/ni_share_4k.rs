use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn share_4k_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let caller = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    match label {
        StepLabel::Share4kDirectory => StepChoice::ShareDirectory(new_u.thread_map[caller].syscall_progress->Some_0,
            if in_domain(old_u, b, old_u.process_map[objects.target].owning_container) {
                Some(new_u.process_map[objects.target].pagetable->Some_0.pagetable_window_locks)
            } else { None },
            match objects.transfer_source {
                Some(parent) => old_u.container_map[parent].owned_pages.difference(new_u.container_map[parent].owned_pages),
                None => Set::empty(),
            }),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn share_4k_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    let thread = u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0];
    let progress = thread.syscall_progress->Some_0;
    match label {
        StepLabel::Share4kDirectory => {
            &&& progress->Share4k_origin is IpcPages ==> u1.thread_map[progress->Share4k_origin->IpcPages_peer] == u2.thread_map[progress->Share4k_origin->IpcPages_peer]
            &&& progress->Share4k_origin is ShareCaller4k ==> u1.thread_map[thread.caller->Some_0] == u2.thread_map[thread.caller->Some_0]
        },
        StepLabel::Share4kLeaf => {
            let source = u1.thread_map[share_4k_objects(u1, cpu_id).source_thread].owning_proc;
            let va = progress->Share4k_source_range.view()[progress->Share4k_shared as int];
            &&& progress->Share4k_origin is IpcPages ==> u1.thread_map[progress->Share4k_origin->IpcPages_peer] == u2.thread_map[progress->Share4k_origin->IpcPages_peer]
            &&& progress->Share4k_origin is ShareCaller4k ==> u1.thread_map[thread.caller->Some_0] == u2.thread_map[thread.caller->Some_0]
            &&& u1.process_map[source].pagetable->Some_0.mapping_4k[va] == u2.process_map[source].pagetable->Some_0.mapping_4k[va]
        },
        _ => true,
    }
}

/// A share directory step on a cpu of `a` charges its running thread or its pages peer outside `b`, and
/// moves at most one page from the running thread's container to a child of that container.
pub proof fn share_4k_directory_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_4k_directory_step_pre(old_u, cpu_id),
        share_4k_directory_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf); }

/// The view of `b` after a share directory step taken by a cpu of `b`, from its view `v` before, the share's objects `objects`
/// (`share_4k_objects`) and the step's `choice`: the running thread's new progress, the target's new window locks when the target
/// lies in `b`, and the pages a new container's share moves from the running thread's container to the child.
#[verifier::opaque]
pub open spec fn share_4k_directory_post_view(v: DomainView, cpu_id: CpuId, objects: Share4kObjects, choice: StepChoice) -> DomainView {
    let caller = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
    let q = objects.quota_thread;
    let funded = if v.threads.dom().contains(q) { v.threads.insert(q, ThreadU { quota_4k: (v.threads[q].quota_4k - 1) as usize, ..v.threads[q] }) } else { v.threads };
    let moved = choice->ShareDirectory_2;
    let tc = objects.target_container;
    let process = v.processes[objects.target];
    let table = process.pagetable->Some_0;
    DomainView {
        containers: match objects.transfer_source {
            None => v.containers,
            Some(parent) => v.containers.insert(parent, ContainerU { owned_pages: v.containers[parent].owned_pages.difference(moved), ..v.containers[parent] })
                .insert(tc, ContainerU { owned_pages: v.containers[tc].owned_pages.union(moved), ..v.containers[tc] }),
        },
        processes: if v.processes.dom().contains(objects.target) {
            v.processes.insert(objects.target, ProcessU { pagetable: Some(PageTableU { pagetable_window_locks: choice->ShareDirectory_1->Some_0, ..table }), ..process })
        } else { v.processes },
        threads: funded.insert(caller, ThreadU { syscall_progress: Some(choice->ShareDirectory_0), ..funded[caller] }),
        ..v
    }
}

/// The view of `b` after a share directory step taken by a cpu of `b` is `share_4k_directory_post_view` of its view before.
pub proof fn share_4k_directory_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        share_4k_directory_step_pre(u, cpu_id), share_4k_directory_step(u, n, cpu_id),
    ensures domain_view(n, b) == share_4k_directory_post_view(domain_view(u, b), cpu_id, share_4k_objects(u, cpu_id), step_choice(StepLabel::Share4kDirectory, u, n, cpu_id, b)),
{
    reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_pre_at); reveal(share_4k_directory_at); reveal(kernel_u_cpu_ownership_wf);
    let caller = u.cpu_array[cpu_id as int].current_thread->Some_0;
    let objects = share_4k_objects(u, cpu_id);
    let choice = step_choice(StepLabel::Share4kDirectory, u, n, cpu_id, b);
    if let Some(parent) = objects.transfer_source {
        assert(in_domain(u, b, objects.target_container)) by {
            reveal(kernel_u_container_tree_wf);
            assert(u.container_map[objects.target_container].uppertree_seq.contains(parent));
            if parent != b { assert(u.container_map[parent].uppertree_seq.contains(b)); }
        };
        assert(n.container_map[parent].owned_pages =~= u.container_map[parent].owned_pages.difference(choice->ShareDirectory_2));
    }
    let (nv, pv) = (domain_view(n, b), share_4k_directory_post_view(domain_view(u, b), cpu_id, objects, choice));
    assert(nv.cpus =~= pv.cpus) by { reveal(share_4k_directory_post_view); };
    assert(nv.containers =~= pv.containers) by { reveal(share_4k_directory_post_view); };
    assert(nv.processes =~= pv.processes) by { reveal(share_4k_directory_post_view); };
    assert(nv.pci_attached =~~= pv.pci_attached) by { reveal(share_4k_directory_post_view); };
    assert(nv.threads =~= pv.threads) by { reveal(share_4k_directory_post_view); };
    assert(nv.endpoints =~= pv.endpoints) by { reveal(share_4k_directory_post_view); };
    assert(nv.held_endpoints =~~= pv.held_endpoints) by { reveal(share_4k_directory_post_view); };
    assert(nv =~~= pv) by { reveal(share_4k_directory_post_view); };
}

/// Equal views of `b` and the same share directory step, taken by a cpu of `b` in both states with the same pages peer or caller and
/// making the same choice, give equal views of `b` afterwards.
pub proof fn share_4k_directory_steps_from_equal_views_and_directory_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU,
    n2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        share_4k_directory_step_pre(u1, cpu_id), share_4k_directory_step(u1, n1, cpu_id),
        share_4k_directory_step_pre(u2, cpu_id), share_4k_directory_step(u2, n2, cpu_id),
        step_choice(StepLabel::Share4kDirectory, u1, n1, cpu_id, b) == step_choice(StepLabel::Share4kDirectory, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Share4kDirectory, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    let thread = u1.thread_map[caller_ptr];
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).threads.dom().contains(caller_ptr) && domain_view(u2, b).threads[caller_ptr] == thread) by { reveal(kernel_u_cpu_ownership_wf); reveal(share_4k_directory_step_pre); };
    assert(share_4k_objects(u1, cpu_id) == share_4k_objects(u2, cpu_id)) by {
        reveal(share_4k_directory_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
        if thread.syscall_progress->Some_0->Share4k_origin is NewContainer {
            let child = thread.syscall_progress->Some_0->Share4k_origin->NewContainer_0.child_container->Some_0;
            if thread.owning_container != b { assert(u1.container_map[thread.owning_container].uppertree_seq.contains(b)); }
            assert(u1.container_map[child].uppertree_seq.contains(thread.owning_container));
            assert(domain_view(u1, b).containers.dom().contains(child) && domain_view(u2, b).containers[child] == u1.container_map[child]);
        }
    };
    share_4k_directory_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    share_4k_directory_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `share_4k_directory_step_lr` preserves isolation.
pub proof fn share_4k_directory_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_4k_directory_step_pre(old_u, cpu_id),
        share_4k_directory_step(old_u, new_u, cpu_id),
    ensures isolated(new_u, a, b),
{
    reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_pre_at); reveal(share_4k_directory_at); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// A share leaf step on a cpu of `a` copies an entry into a process of `a` or of its pages peer outside `b`.
pub proof fn share_4k_leaf_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_4k_leaf_step_pre(old_u, cpu_id),
        share_4k_leaf_step(old_u, new_u, cpu_id),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_pre_at); reveal(share_4k_leaf_at); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf); }

/// The view of `b` after a share leaf taken by a cpu of `b`, from its view `v` before the step and `inputs`
/// (`share_4k_leaf_post_view_inputs`): the target process and the copied source entry.
#[verifier::opaque]
pub open spec fn share_4k_leaf_post_view(v: DomainView, cpu_id: CpuId, inputs: (RwLockProcessPtr, MapEntry)) -> DomainView {
    let (target, entry) = inputs;
    let thrd_ptr = v.cpus[cpu_id as int]->Some_0.current_thread->Some_0;
    let thread = v.threads[thrd_ptr];
    let progress = thread.syscall_progress->Some_0;
    let process = v.processes[target];
    let pt = process.pagetable->Some_0;
    let va = progress->Share4k_target_range.view()[progress->Share4k_shared as int];
    DomainView {
        threads: v.threads.insert(thrd_ptr, ThreadU { syscall_progress: share_4k_progress_after_leaf(thread.syscall_progress), ..thread }),
        processes: if v.processes.dom().contains(target) {
            v.processes.insert(target, ProcessU { pagetable: Some(PageTableU { mapping_4k: pt.mapping_4k.insert(va, entry), ..pt }), ..process })
        } else { v.processes }, ..v
    }
}

/// The objects a share leaf from `u` to `n` on a cpu of `b` reads besides the view of `b` before it: the target process, which the
/// direction of a pages rendezvous fixes, and the copied entry of the source process, which may be the pages peer's.
pub open spec fn share_4k_leaf_post_view_inputs(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> (RwLockProcessPtr, MapEntry) {
    let progress = u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0;
    let source = u.thread_map[share_4k_objects(u, cpu_id).source_thread].owning_proc;
    (share_4k_objects(u, cpu_id).target, u.process_map[source].pagetable->Some_0.mapping_4k[progress->Share4k_source_range.view()[progress->Share4k_shared as int]])
}

/// The view of `b` after a share leaf taken by a cpu of `b` is `share_4k_leaf_post_view` of its view before.
pub proof fn share_4k_leaf_step_implies_domain_view_is_post_view(u: KernelU, n: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u),
        u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b),
        share_4k_leaf_step_pre(u, cpu_id), share_4k_leaf_step(u, n, cpu_id),
    ensures domain_view(n, b) == share_4k_leaf_post_view(domain_view(u, b), cpu_id, share_4k_leaf_post_view_inputs(u, n, cpu_id, b)),
{
    assert(domain_view(n, b) =~~= share_4k_leaf_post_view(domain_view(u, b), cpu_id, share_4k_leaf_post_view_inputs(u, n, cpu_id, b))) by {
        reveal(share_4k_leaf_post_view); reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_pre_at); reveal(share_4k_leaf_at);
        reveal(kernel_u_cpu_ownership_wf);
    };
}

/// Equal views of `b` and the same share leaf, taken by a cpu of `b` in both states with the same pages peer and the same source
/// entry, give equal views of `b` afterwards. The target of a new container's share is the root process of a child of the running
/// thread's container, and that of a caller share is the process of the running thread's caller, both in `b`.
pub proof fn share_4k_leaf_steps_from_equal_views_and_peer_objects_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU,
    cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        share_4k_leaf_step_pre(u1, cpu_id), share_4k_leaf_step(u1, n1, cpu_id),
        share_4k_leaf_step_pre(u2, cpu_id), share_4k_leaf_step(u2, n2, cpu_id),
        step_choice(StepLabel::Share4kLeaf, u1, n1, cpu_id, b) == step_choice(StepLabel::Share4kLeaf, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Share4kLeaf, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let caller_ptr = u1.cpu_array[cpu_id as int].current_thread->Some_0;
    let thread = u1.thread_map[caller_ptr];
    assert(domain_view(u2, b).cpus[cpu_id as int] == Some(u1.cpu_array[cpu_id as int]));
    assert(domain_view(u1, b).containers.dom().contains(b) && domain_view(u2, b).containers.dom().contains(b));
    assert(domain_view(u2, b).threads.dom().contains(caller_ptr) && domain_view(u2, b).threads[caller_ptr] == thread) by { reveal(kernel_u_cpu_ownership_wf); reveal(share_4k_leaf_step_pre); };
    assert(share_4k_objects(u1, cpu_id) == share_4k_objects(u2, cpu_id)) by {
        reveal(share_4k_leaf_step_pre); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
        if thread.syscall_progress->Some_0->Share4k_origin is NewContainer {
            let child = thread.syscall_progress->Some_0->Share4k_origin->NewContainer_0.child_container->Some_0;
            assert(domain_view(u1, b).containers.dom().contains(child) && domain_view(u2, b).containers[child] == u1.container_map[child]);
        }
    };
    share_4k_leaf_step_implies_domain_view_is_post_view(u1, n1, cpu_id, b);
    share_4k_leaf_step_implies_domain_view_is_post_view(u2, n2, cpu_id, b);
}

/// The step of `share_4k_leaf_step_lr` preserves isolation. `progress` is the running thread's share and
/// `source` the process whose entry it copies. A source process outside `a` is the pages peer's, and the
/// page it shares is one no process of `b` maps in its page table or IOMMU table or covers with a 2M or 1G page-table entry.
pub proof fn share_4k_leaf_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, progress: SyscallProgress, source: RwLockProcessPtr, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        share_4k_leaf_step_pre(old_u, cpu_id),
        share_4k_leaf_step(old_u, new_u, cpu_id),
        progress == old_u.thread_map[old_u.cpu_array[cpu_id as int].current_thread->Some_0].syscall_progress->Some_0,
        source == old_u.thread_map[share_4k_objects(old_u, cpu_id).source_thread].owning_proc,
        !in_domain(old_u, a, old_u.process_map[source].owning_container) ==> {
            let shared = old_u.process_map[source].pagetable->Some_0.mapping_4k[progress->Share4k_source_range.view()[progress->Share4k_shared as int]].addr;
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger old_u.process_map[q].pagetable->Some_0.mapping_4k[v]]
                old_u.process_map.dom().contains(q) && in_domain(old_u, b, old_u.process_map[q].owning_container) && old_u.process_map[q].pagetable is Some && old_u.process_map[q].pagetable->Some_0.mapping_4k.dom().contains(v)
                    ==> old_u.process_map[q].pagetable->Some_0.mapping_4k[v].addr != shared
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger old_u.process_map[q].iommu_table->Some_0.mapping_4k[v]]
                old_u.process_map.dom().contains(q) && in_domain(old_u, b, old_u.process_map[q].owning_container) && old_u.process_map[q].iommu_table is Some && old_u.process_map[q].iommu_table->Some_0.mapping_4k.dom().contains(v)
                    ==> old_u.process_map[q].iommu_table->Some_0.mapping_4k[v].addr != shared
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger old_u.process_map[q].pagetable->Some_0.mapping_2m[v]]
                old_u.process_map.dom().contains(q) && in_domain(old_u, b, old_u.process_map[q].owning_container) && old_u.process_map[q].pagetable is Some && old_u.process_map[q].pagetable->Some_0.mapping_2m.dom().contains(v)
                    ==> !(old_u.process_map[q].pagetable->Some_0.mapping_2m[v].addr <= shared < old_u.process_map[q].pagetable->Some_0.mapping_2m[v].addr + 0x200000)
            &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger old_u.process_map[q].pagetable->Some_0.mapping_1g[v]]
                old_u.process_map.dom().contains(q) && in_domain(old_u, b, old_u.process_map[q].owning_container) && old_u.process_map[q].pagetable is Some && old_u.process_map[q].pagetable->Some_0.mapping_1g.dom().contains(v)
                    ==> !(old_u.process_map[q].pagetable->Some_0.mapping_1g[v].addr <= shared < old_u.process_map[q].pagetable->Some_0.mapping_1g[v].addr + 0x4000_0000)
        },
    ensures isolated(new_u, a, b),
{
    let target = share_4k_objects(old_u, cpu_id).target;
    let source_va = progress->Share4k_source_range.view()[progress->Share4k_shared as int];
    let target_va = progress->Share4k_target_range.view()[progress->Share4k_shared as int];
    let entry = old_u.process_map[source].pagetable->Some_0.mapping_4k[source_va];
    assert(old_u.process_map.dom().contains(source) && old_u.process_map[source].pagetable is Some && old_u.process_map[source].pagetable->Some_0.mapping_4k.dom().contains(source_va)
        && old_u.process_map.dom().contains(target) && old_u.process_map[target].pagetable is Some && old_u.thread_map.dom().contains(old_u.cpu_array[cpu_id as int].current_thread->Some_0))
        by { reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_pre_at); }
    assert(!in_domain(old_u, b, old_u.process_map[target].owning_container)) by {
        reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_pre_at); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_container_tree_wf);
    }
    let w = memory_view(old_u, b);
    assert(in_domain(old_u, a, old_u.process_map[source].owning_container)
        ==> memory_view(old_u, a).pt_4k.dom().contains((source, source_va)) && memory_view(old_u, a).pt_4k[(source, source_va)] == entry.addr);
    assert(forall|y: (RwLockProcessPtr, VAddr)| #![trigger w.pt_4k[y]] w.pt_4k.dom().contains(y) ==> w.pt_4k[y] != entry.addr);
    assert(forall|y: (RwLockProcessPtr, VAddr)| #![trigger w.iommu_4k[y]] w.iommu_4k.dom().contains(y) ==> w.iommu_4k[y] != entry.addr);
    assert(forall|y: (RwLockProcessPtr, VAddr)| #![trigger w.pt_2m[y]] w.pt_2m.dom().contains(y) ==> !in_2m_frame(w.pt_2m[y], entry.addr)) by { reveal(in_2m_frame); };
    assert(forall|y: (RwLockProcessPtr, VAddr)| #![trigger w.pt_1g[y]] w.pt_1g.dom().contains(y) ==> !in_1g_frame(w.pt_1g[y], entry.addr)) by { reveal(in_1g_frame); };
    assert({
        &&& new_u.container_map == old_u.container_map && new_u.endpoint_map == old_u.endpoint_map
        &&& new_u.process_map.dom() =~= old_u.process_map.dom() && new_u.thread_map.dom() =~= old_u.thread_map.dom()
        &&& new_u.process_map[target].pagetable->Some_0.mapping_4k == old_u.process_map[target].pagetable->Some_0.mapping_4k.insert(target_va, entry)
        &&& forall|p: RwLockProcessPtr| #![trigger new_u.process_map[p]] {
            &&& new_u.process_map[p].owning_container == old_u.process_map[p].owning_container && new_u.process_map[p].iommu_table == old_u.process_map[p].iommu_table
            &&& (new_u.process_map[p].pagetable is Some) == (old_u.process_map[p].pagetable is Some)
            &&& new_u.process_map[p].pagetable->Some_0.mapping_2m == old_u.process_map[p].pagetable->Some_0.mapping_2m
            &&& new_u.process_map[p].pagetable->Some_0.mapping_1g == old_u.process_map[p].pagetable->Some_0.mapping_1g
            &&& p != target ==> new_u.process_map[p].pagetable == old_u.process_map[p].pagetable
        }
        &&& forall|t: RwLockThreadPtr| #![trigger new_u.thread_map[t]]
            new_u.thread_map[t].owning_container == old_u.thread_map[t].owning_container && new_u.thread_map[t].state == old_u.thread_map[t].state
    }) by { reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); }
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b); memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u, new_u, a, b);
}
} // verus!
