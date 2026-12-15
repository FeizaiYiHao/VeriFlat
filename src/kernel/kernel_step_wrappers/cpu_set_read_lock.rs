use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_sets_equal};
use crate::*;

verus! {
/// Changing only the lock mode of the cpu set of the container `ctn_ptr`, with its mark kept, changes only that
/// container's cpu-set lock mode in the projection.
pub proof fn kernel_cpu_set_lock_mode_changed_implies_u_step(before: &KernelK, after: &KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        container_cpu_set_wf(after.ctn_mp, after.cpu_set_mp),
        *after == (KernelK { cpu_set_mp: after.cpu_set_mp, ..*before }),
        before.ctn_mp.dom().contains(ctn_ptr),
        after.cpu_set_mp.unchanged_except(&before.cpu_set_mp, before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set),
        after.cpu_set_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed()
            == before.cpu_set_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed(),
    ensures
        kernel_k_to_kernel_u(*before).ctn_mp.dom().contains(ctn_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let cpu_set_lock = after.cpu_set_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u();
            kernel_k_to_kernel_u(*after) == (KernelU { ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock, ..pre.ctn_mp[ctn_ptr] }), ..pre })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let cpu_set_lock = after.cpu_set_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u();
    container_cpu_set_wf_container_at(after.ctn_mp, after.cpu_set_mp, ctn_ptr);
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock, ..pre.ctn_mp[ctn_ptr] }), c => {
        if before.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); container_cpu_set_wf_container_at(after.ctn_mp, after.cpu_set_mp, c);
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_thread_map_unchanged_implies_u_thread_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// Changing only the PCID allocator of the container `ctn_ptr` changes only that container's projected free PCIDs, to the
/// allocator's new free stack.
pub proof fn kernel_pcid_allocator_changed_implies_u_container_free_pcids(before: &KernelK, after: &KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        container_pcid_allocator_wf(after.ctn_mp, after.pcid_allc_mp),
        *after == (KernelK { pcid_allc_mp: after.pcid_allc_mp, ..*before }),
        before.ctn_mp.dom().contains(ctn_ptr),
        after.pcid_allc_mp.unchanged_except(&before.pcid_allc_mp, before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let free_pcids = after.pcid_allc_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr).view().free_stack.view();
            kernel_k_to_kernel_u(*after) == (KernelU { ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU { free_pcids, ..pre.ctn_mp[ctn_ptr] }), ..pre })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let free_pcids = after.pcid_allc_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr).view().free_stack.view();
    container_pcid_allocator_wf_container_at(after.ctn_mp, after.pcid_allc_mp, ctn_ptr); kernel_container_projection_at(before, ctn_ptr); kernel_container_projection_at(after, ctn_ptr);
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp.insert(ctn_ptr, ContainerU { free_pcids, ..pre.ctn_mp[ctn_ptr] }), c => {
        if before.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); container_pcid_allocator_wf_container_at(after.ctn_mp, after.pcid_allc_mp, c);
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_thread_map_unchanged_implies_u_thread_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// Changing only the lock mode of the PCID allocator of the container `ctn_ptr` leaves the projection unchanged.
pub proof fn kernel_pcid_allocator_lock_mode_changed_implies_u_eq(before: &KernelK, after: &KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        container_pcid_allocator_wf(after.ctn_mp, after.pcid_allc_mp),
        *after == (KernelK { pcid_allc_mp: after.pcid_allc_mp, ..*before }),
        before.ctn_mp.dom().contains(ctn_ptr),
        after.pcid_allc_mp.unchanged_except(&before.pcid_allc_mp, before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
        after.pcid_allc_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr).view()
            == before.pcid_allc_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr).view(),
    ensures
        kernel_k_to_kernel_u(*after) == kernel_k_to_kernel_u(*before),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    container_pcid_allocator_wf_container_at(after.ctn_mp, after.pcid_allc_mp, ctn_ptr);
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp, c => {
        if before.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); container_pcid_allocator_wf_container_at(after.ctn_mp, after.pcid_allc_mp, c);
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_thread_map_unchanged_implies_u_thread_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// After a TLB flush recorded at `snap`, page-table ghost changes keeping lock states, mappings, window locks with `cpu_id` releasing
/// its read hold on `ctn_ptr`'s cpu set (`pre`) drop that reader; then changing only `thrd_ptr`'s syscall progress (`post`) also sets
/// that progress.
pub proof fn kernel_cpu_tlb_flushed_cpu_set_runlocked_and_progress_changed_implies_u_step(
    snap: &KernelK, pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, thrd_ptr: RwLockThreadPtr,
)
    requires
        pre.inv(),
        *pre == (KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, cpu_set_mp: pre.cpu_set_mp, ..*snap }),
        pre.pt_mp.dom() == snap.pt_mp.dom(),
        forall|pt: RwLockPageTableRoot| #![trigger pre.pt_mp.spec_index(pt)] snap.pt_mp.dom().contains(pt) ==> {
            &&& pre.pt_mp.spec_index(pt).locking_thread() == snap.pt_mp.spec_index(pt).locking_thread()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_4k() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_4k()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_2m() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_2m()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_1g() == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).mapping_1g()
            &&& pre.pt_mp.spec_index(pt).view().higher.pci.mapping_counts() == snap.pt_mp.spec_index(pt).view().higher.pci.mapping_counts()
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).lower.pt_window_locks == whole_pagetable(snap.pt_mp, snap.pt_lower.view(), pt).lower.pt_window_locks
        },
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.cpu_set_mp.unchanged_except(&snap.cpu_set_mp, pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set),
        pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed() == snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed(),
        snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u().read_held_by(cpu_id),
        pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u()
            == snap.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u().without_reader(cpu_id),
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*pre }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*snap).ctn_mp.dom().contains(ctn_ptr),
        kernel_k_to_kernel_u(*snap).thrd_mp.dom().contains(thrd_ptr),
        kernel_k_to_kernel_u(*snap).ctn_mp[ctn_ptr].cpu_set_lock.read_held_by(cpu_id),
        ({
            let pre_u = kernel_k_to_kernel_u(*snap);
            let unlocked = pre_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: pre_u.ctn_mp[ctn_ptr].cpu_set_lock.without_reader(cpu_id), ..pre_u.ctn_mp[ctn_ptr] });
            &&& kernel_k_to_kernel_u(*pre) == (KernelU { ctn_mp: unlocked, ..pre_u })
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                thrd_mp: pre_u.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thrd_mp[thrd_ptr] }),
                ctn_mp: unlocked,
                ..pre_u
            })
        }),
{
    let ghost_tables = KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, ..*snap };
    reveal(kernel_cpu_nonlock_fields_unchanged); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(snap); kernel_container_projection_at(snap, ctn_ptr);
    kernel_cpu_tlb_updated_implies_u_step(snap, &ghost_tables); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(snap, &ghost_tables);
    kernel_cpu_set_lock_mode_changed_implies_u_step(&ghost_tables, pre, ctn_ptr);
    kernel_thread_syscall_progress_changed_implies_u_step(pre, post, thrd_ptr);
}

impl KernelK {
    /// Records the section that read-locked the cpu set of the container `ctn_ptr` for the running cpu, or kept that cpu's
    /// read hold on it, and otherwise changed only cpu state, TLBs, needflush flags, and page-table ghost state that keeps
    /// every table's lock state and mappings: the recorded step adds the running cpu to that cpu set's readers in the
    /// projection and, at most, clears the TLB entry for `pcid` of cpu `cpu_id`, which `ctn_ptr` owns.
    pub proof fn kernel_step_boundary_cpu_tlb_updated_cpu_set_rlocked(
        tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps, cpu_id: CpuId, pcid: Pcid, flushed: bool, ctn_ptr: RwLockContainerPtr,
    )
        requires
            *old(self) == (KernelK {
                cpu_arr: old(self).cpu_arr, cpu_tlb: old(self).cpu_tlb, pcid_needflush: old(self).pcid_needflush, pt_mp: old(self).pt_mp, pt_lower: old(self).pt_lower,
                cpu_set_mp: old(self).cpu_set_mp, cpu_op: old(self).cpu_op, ..old(steps).snapshot_k()
            }),
            old(self).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view(),
            forall|cpu: CpuId| #![trigger old(self).cpu_arr.spec_index(cpu)] index_valid(NUM_CPUS, cpu) ==>
                old(self).cpu_arr.spec_index(cpu).value.locking_thread() == old(steps).snapshot_k().cpu_arr.spec_index(cpu).value.locking_thread(),
            old(self).pt_mp.dom() == old(steps).snapshot_k().pt_mp.dom(),
            forall|pt: RwLockPageTableRoot| #![trigger old(self).pt_mp.spec_index(pt)] old(steps).snapshot_k().pt_mp.dom().contains(pt) ==> {
                &&& old(self).pt_mp.spec_index(pt).locking_thread() == old(steps).snapshot_k().pt_mp.spec_index(pt).locking_thread()
                &&& whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pt).mapping_4k() == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pt).mapping_4k()
                &&& whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pt).mapping_2m() == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pt).mapping_2m()
                &&& whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pt).mapping_1g() == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pt).mapping_1g()
                &&& old(self).pt_mp.spec_index(pt).view().higher.pci.mapping_counts() == old(steps).snapshot_k().pt_mp.spec_index(pt).view().higher.pci.mapping_counts()
                &&& whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pt).lower.pt_window_locks
                    == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pt).lower.pt_window_locks
            },
            old(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &KernelK { pcid_needflush: old(steps).snapshot_k().pcid_needflush, ..*old(self) }),
            forall|c: CpuId, p: Pcid| #![trigger old(self).pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid)
                ==> old(self).pcid_needflush.spec_index(c, p).view().needflush == old(steps).snapshot_k().pcid_needflush.spec_index(c, p).view().needflush,
            old(self).pcid_needflush.spec_index(cpu_id, pcid).view().needflush == !flushed,
            index_valid(NUM_CPUS, cpu_id),
            pcid_valid(pcid),
            old(self).cpu_tlb.view() == if flushed {
                old(steps).snapshot_k().cpu_tlb.view().insert((cpu_id, pcid), old(self).cpu_tlb.spec_index((cpu_id, pcid)))
            } else { old(steps).snapshot_k().cpu_tlb.view() },
            flushed ==> cpu_tlb_subset_of_cacheable(*old(self), cpu_id, pcid, old(self).cpu_tlb.spec_index((cpu_id, pcid)), old(self).cpu_tlb.structure_cache((cpu_id, pcid))),
            old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
            old(self).ctn_mp.dom().contains(ctn_ptr),
            old(self).cpu_set_mp.unchanged_except(&old(steps).snapshot_k().cpu_set_mp, old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set),
            old(self).cpu_set_mp.spec_index(old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed()
                == old(steps).snapshot_k().cpu_set_mp.spec_index(old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed(),
            old(self).cpu_set_mp.spec_index(old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u()
                == old(steps).snapshot_k().cpu_set_mp.spec_index(old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u().with_reader(old(lctx).cpu_id()),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            forall|j: int| #![trigger final(steps).view()[j]] old(steps).view().len() <= j < final(steps).view().len() ==> {
                let old_u = final(steps).view()[j].old_u;
                let locked = KernelU { ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: old_u.ctn_mp[ctn_ptr].cpu_set_lock.with_reader(old(lctx).cpu_id()), ..old_u.ctn_mp[ctn_ptr] }), ..old_u };
                final(steps).view()[j].new_u == locked || kernel_u_cpu_tlb_pcid_flushed(locked, final(steps).view()[j].new_u, pcid, Some(ctn_ptr))
            },
            old(steps).snapshot_u().ctn_mp.dom().contains(ctn_ptr),
            kernel_k_to_kernel_u(*old(self)) == (KernelU {
                cpu_tlb: cpu_tlb_to_u(*old(self)),
                ctn_mp: old(steps).snapshot_u().ctn_mp.insert(ctn_ptr,
                    ContainerU { cpu_set_lock: old(steps).snapshot_u().ctn_mp[ctn_ptr].cpu_set_lock.with_reader(old(lctx).cpu_id()), ..old(steps).snapshot_u().ctn_mp[ctn_ptr] }),
                ..old(steps).snapshot_u()
            }),
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            old(steps).snapshot_u().ctn_mp[ctn_ptr].cpu_set_lock == old(steps).snapshot_k().cpu_set_mp.spec_index(old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).lock_state_u(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            final(lctx).lock_phase() is Acquire,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(self))),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
    {
        use_type_invariant(&*steps);
        let snap = steps.snapshot_k();
        let mid = KernelK { cpu_set_mp: self.cpu_set_mp, ..snap };
        let locked = KernelU {
            ctn_mp: steps.snapshot_u().ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: steps.snapshot_u().ctn_mp[ctn_ptr].cpu_set_lock.with_reader(lctx.cpu_id()), ..steps.snapshot_u().ctn_mp[ctn_ptr] }),
            ..steps.snapshot_u()
        };
        kernel_cpu_set_lock_mode_changed_implies_u_step(&snap, &mid, ctn_ptr); kernel_container_projection_at(&snap, ctn_ptr);
        assert(kernel_k_to_kernel_u(*self) == (KernelU { cpu_tlb: cpu_tlb_to_u(*self), ..locked })) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged);
            kernel_cpu_tlb_updated_implies_u_step(&mid, &*self);
        };
        assert(locked != kernel_k_to_kernel_u(*self) ==> kernel_u_cpu_tlb_pcid_flushed(locked, kernel_k_to_kernel_u(*self), pcid, Some(ctn_ptr))) by {
            reveal(kernel_u_cpu_tlb_pcid_flushed); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&snap);
            if locked != kernel_k_to_kernel_u(*self) {
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged); kernel_cpu_projection_at(&snap, cpu_id);
                let new_tlb = cpu_tlb_to_u(*self);
                assert(self.cpu_tlb.view().dom().contains((cpu_id, pcid)) && (!locked.cpu_tlb.dom().contains((cpu_id, pcid)) || locked.cpu_tlb[(cpu_id, pcid)] != new_tlb[(cpu_id, pcid)])) by {
                    if !self.cpu_tlb.view().dom().contains((cpu_id, pcid)) || locked.cpu_tlb.dom().contains((cpu_id, pcid)) && locked.cpu_tlb[(cpu_id, pcid)] == new_tlb[(cpu_id, pcid)] {
                        assert_maps_equal!(locked.cpu_tlb, new_tlb, key => {});
                    }
                };
                if flushed { cpu_tlb_subset_of_cacheable_implies_cpu_tlb_subset_of_cacheable_u(self, cpu_id, pcid, self.cpu_tlb.spec_index((cpu_id, pcid)), self.cpu_tlb.structure_cache((cpu_id, pcid))); }
                assert_sets_equal!(new_tlb.dom().filter(|key: (CpuId, Pcid)| !locked.cpu_tlb.dom().contains(key) || locked.cpu_tlb[key] != new_tlb[key]), set![(cpu_id, pcid)]);
            }
        };
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        reveal(LockedMap::typed_lock_map_aligned);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
    }
}
}
