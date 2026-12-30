// Module group: `cpu_set_read_lock`, `cpu_tlb_va_flushed`, `container_quota_2m`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_sets_equal, assert_seqs_equal};
use crate::*;

// ---- cpu_set_read_lock.rs ----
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
            pcid_needflush_bits_unchanged_except(old(self).pcid_needflush, old(steps).snapshot_k().pcid_needflush, cpu_id, pcid),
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
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
    }
}
}

// ---- cpu_tlb_va_flushed.rs ----
verus! {
/// Under the kernel invariant, what CPU `cpu_id` may hold under `pcid` in K right after a per-address flush it may also
/// hold in the user projection.
pub proof fn kernel_cpu_tlb_va_range_flushed_implies_u_va_range_flushed(krnl: &KernelK, cpu_id: CpuId, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool, old_tlb: SingleTLB, tlb: SingleTLB,
    cache: PagingStructureCache)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid != KERNEL_DEFAULT_PCID,
        cpu_tlb_va_range_flushed(*krnl, cpu_id, pcid, start_va, len, stride_2m, old_tlb, tlb, cache),
    ensures
        cpu_tlb_va_range_flushed_u(kernel_k_to_kernel_u(*krnl), cpu_id, pcid, start_va, len, stride_2m, old_tlb, tlb),
{
    let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    kernel_cpu_user_projection_at(krnl, cpu_id);
    if cpu.current_pcid == pcid && cpu.current_pt is Some {
        cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, cpu.current_prc->Some_0); kernel_process_user_projection_at(krnl, cpu.current_prc->Some_0);
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), cpu.current_pt->Some_0); reveal(WholePageTable::wf_mapping_4k); reveal(WholePageTable::wf_mapping_2m); reveal(PageTableHigher::wf_mapping_1g);
        broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_va_1g_valid_index_roundtrip,
            WholePageTable::spec_resolve_mapping_4k_l1_some_implies_spec_nonempty_4k_l1_eq, WholePageTable::spec_resolve_mapping_2m_l2_some_implies_spec_nonempty_2m_l2_eq;
    }
    assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u_unfolded(*krnl)) by { reveal(kernel_k_to_kernel_u); };
}

/// A section that changes only the TLB projection, by a per-address flush of the entry of cpu `cpu_id`, owned by the container
/// `ctn`, for `pcid` in K when `flushed`, and otherwise at most by marking that entry, is that flush in the projection whenever
/// the projection changes: a marked entry of a PCID the cpu does not run shows nothing.
pub proof fn kernel_cpu_tlb_va_flushed_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool, ctn: RwLockContainerPtr,
    flushed: bool)
    requires
        post.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn,
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        kernel_k_to_kernel_u(*post) == (KernelU { cpu_tlb: cpu_tlb_to_u(*post), ..kernel_k_to_kernel_u(*pre) }),
        kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr),
        pre.cpu_tlb.view().dom().contains((cpu_id, pcid)),
        post.cpu_tlb.view() == if flushed { pre.cpu_tlb.view().insert((cpu_id, pcid), post.cpu_tlb.spec_index((cpu_id, pcid))) } else { pre.cpu_tlb.view() },
        flushed ==> cpu_tlb_va_range_flushed(*post, cpu_id, pcid, start_va, len, stride_2m, pre.cpu_tlb.spec_index((cpu_id, pcid)), post.cpu_tlb.spec_index((cpu_id, pcid)),
            post.cpu_tlb.structure_cache((cpu_id, pcid))),
        pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, cpu_id, pcid),
        !flushed ==> post.pcid_needflush.spec_index(cpu_id, pcid).view().needflush,
        post.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || !pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush
            || post.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
    ensures
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post) ==> {
            &&& kernel_u_cpu_tlb_va_flushed(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, pcid, start_va, len, stride_2m, ctn)
            &&& kernel_k_to_kernel_u(*post).cpu_tlb == kernel_k_to_kernel_u(*pre).cpu_tlb.insert((cpu_id, pcid), kernel_k_to_kernel_u(*post).cpu_tlb[(cpu_id, pcid)])
        },
{
    reveal(kernel_u_cpu_tlb_va_flushed); reveal(kernel_cpu_nonlock_fields_unchanged);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_cpu_projection_at(pre, cpu_id);
    let old_tlb = cpu_tlb_to_u(*pre);
    let new_tlb = cpu_tlb_to_u(*post);
    if kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post) {
        assert(old_tlb[(cpu_id, pcid)] != new_tlb[(cpu_id, pcid)]) by { if old_tlb[(cpu_id, pcid)] == new_tlb[(cpu_id, pcid)] { assert_maps_equal!(old_tlb, new_tlb, key => {}); } };
        assert_maps_equal!(new_tlb, old_tlb.insert((cpu_id, pcid), new_tlb[(cpu_id, pcid)]), key => {});
        if flushed && (!post.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || post.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid) {
            kernel_cpu_tlb_va_range_flushed_implies_u_va_range_flushed(post, cpu_id, pcid, start_va, len, stride_2m, pre.cpu_tlb.spec_index((cpu_id, pcid)), post.cpu_tlb.spec_index((cpu_id, pcid)),
                post.cpu_tlb.structure_cache((cpu_id, pcid)));
        }
    }
}

impl KernelK {
    /// The per-address twin of `kernel_step_boundary_cpu_tlb_updated_cpu_set_rlocked`: the recorded step adds the running
    /// cpu to the readers of the cpu set of the container `ctn_ptr` in the projection and, at most, flushes the `len`
    /// addresses, 4K or 2M apart by `stride_2m`, from `start_va` in the TLB entry for `pcid` of cpu `cpu_id`, which `ctn_ptr` owns.
    pub proof fn kernel_step_boundary_cpu_tlb_va_flushed_cpu_set_rlocked(
        tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps, cpu_id: CpuId, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool, flushed: bool,
        ctn_ptr: RwLockContainerPtr,
    )
        requires
            *old(self) == (KernelK {
                cpu_arr: old(self).cpu_arr, cpu_tlb: old(self).cpu_tlb, pcid_needflush: old(self).pcid_needflush, pt_mp: old(self).pt_mp, pt_lower: old(self).pt_lower,
                cpu_set_mp: old(self).cpu_set_mp, cpu_op: old(self).cpu_op, ..old(steps).snapshot_k()
            }),
            old(self).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view(),
            forall|cpu: CpuId| #![trigger old(self).cpu_arr.spec_index(cpu)] index_valid(NUM_CPUS, cpu) ==> old(self).cpu_arr.spec_index(cpu).value.locking_thread() == old(steps).snapshot_k().cpu_arr.spec_index(cpu).value.locking_thread(),
            old(self).pt_mp.dom() == old(steps).snapshot_k().pt_mp.dom(),
            forall|pt: RwLockPageTableRoot| #![trigger old(self).pt_mp.spec_index(pt)] old(steps).snapshot_k().pt_mp.dom().contains(pt) ==> {
                &&& old(self).pt_mp.spec_index(pt).locking_thread() == old(steps).snapshot_k().pt_mp.spec_index(pt).locking_thread()
                &&& whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pt).mapping_4k() == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pt).mapping_4k()
                &&& whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pt).mapping_2m() == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pt).mapping_2m()
                &&& whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pt).mapping_1g() == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pt).mapping_1g()
                &&& old(self).pt_mp.spec_index(pt).view().higher.pci.mapping_counts() == old(steps).snapshot_k().pt_mp.spec_index(pt).view().higher.pci.mapping_counts()
                &&& whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), pt).lower.pt_window_locks == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pt).lower.pt_window_locks
            },
            old(self).inv(),
            old(steps).snapshot_k().inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &KernelK { pcid_needflush: old(steps).snapshot_k().pcid_needflush, ..*old(self) }),
            pcid_needflush_bits_unchanged_except(old(self).pcid_needflush, old(steps).snapshot_k().pcid_needflush, cpu_id, pcid),
            !flushed ==> old(self).pcid_needflush.spec_index(cpu_id, pcid).view().needflush,
            old(self).pcid_needflush.spec_index(cpu_id, pcid).view().needflush || !old(steps).snapshot_k().pcid_needflush.spec_index(cpu_id, pcid).view().needflush
                || old(self).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
            index_valid(NUM_CPUS, cpu_id),
            pcid_valid(pcid),
            pcid != KERNEL_DEFAULT_PCID,
            old(self).cpu_tlb.view() == if flushed {
                old(steps).snapshot_k().cpu_tlb.view().insert((cpu_id, pcid), old(self).cpu_tlb.spec_index((cpu_id, pcid)))
            } else { old(steps).snapshot_k().cpu_tlb.view() },
            flushed ==> cpu_tlb_va_range_flushed(*old(self), cpu_id, pcid, start_va, len, stride_2m, old(steps).snapshot_k().cpu_tlb.spec_index((cpu_id, pcid)), old(self).cpu_tlb.spec_index((cpu_id, pcid)),
                old(self).cpu_tlb.structure_cache((cpu_id, pcid))),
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
                let new_u = final(steps).view()[j].new_u;
                new_u == locked || ({
                    &&& kernel_u_cpu_tlb_va_flushed(locked, new_u, cpu_id, pcid, start_va, len, stride_2m, ctn_ptr)
                    &&& new_u == (KernelU { cpu_tlb: new_u.cpu_tlb, ..locked })
                    &&& new_u.cpu_tlb == locked.cpu_tlb.insert((cpu_id, pcid), new_u.cpu_tlb[(cpu_id, pcid)])
                })
            },
            old(steps).snapshot_u().ctn_mp.dom().contains(ctn_ptr),
            kernel_k_to_kernel_u(*old(self)) == (KernelU {
                cpu_tlb: cpu_tlb_to_u(*old(self)),
                ctn_mp: old(steps).snapshot_u().ctn_mp.insert(ctn_ptr,
                    ContainerU { cpu_set_lock: old(steps).snapshot_u().ctn_mp[ctn_ptr].cpu_set_lock.with_reader(old(lctx).cpu_id()), ..old(steps).snapshot_u().ctn_mp[ctn_ptr] }),
                ..old(steps).snapshot_u()
            }),
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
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
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged); kernel_cpu_tlb_updated_implies_u_step(&mid, &*self);
        };
        kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&snap);
        assert(snap.cpu_tlb.view().dom().contains((cpu_id, pcid))) by { reveal(CpuTLB::inv); };
        assert(kernel_cpu_nonlock_fields_unchanged(mid.cpu_arr, self.cpu_arr)) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
        kernel_cpu_tlb_va_flushed_implies_u_step(&mid, &*self, cpu_id, pcid, start_va, len, stride_2m, ctn_ptr, flushed);
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
    }
}
}

// ---- container_quota_2m.rs ----
verus! {
/// Changing only the 2M allocator quota of `container`, by `delta`, changes only that container's `quota_2m` in the projection.
pub proof fn kernel_container_quota_2m_changed_implies_u_step(pre: &KernelK, post: &KernelK, container: RwLockContainerPtr, delta: int)
    requires
        kernel_container_quota_2m_changed(pre, post, container, delta),
        delta > 0,
    ensures
        kernel_k_to_kernel_u(*pre).ctn_mp.dom().contains(container),
        kernel_k_to_kernel_u(*post).ctn_mp[container].quota_2m as int == kernel_k_to_kernel_u(*pre).ctn_mp[container].quota_2m as int + delta,
        kernel_k_to_kernel_u(*post) == (KernelU {
            ctn_mp: kernel_k_to_kernel_u(*pre).ctn_mp.insert(container, ContainerU {
                quota_2m: (kernel_k_to_kernel_u(*pre).ctn_mp[container].quota_2m as int + delta) as usize,
                ..kernel_k_to_kernel_u(*pre).ctn_mp[container]
            }), ..kernel_k_to_kernel_u(*pre)
        }),
{
    reveal(kernel_container_quota_2m_changed); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_thread_nonlock_fields_unchanged);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    if pre.ctn_mp.dom().contains(container) { kernel_container_projection_at(pre, container); } if post.ctn_mp.dom().contains(container) { kernel_container_projection_at(post, container); }
    assert_maps_equal!(after.ctn_mp, before.ctn_mp.insert(container, ContainerU {
        quota_2m: (before.ctn_mp[container].quota_2m as int + delta) as usize, ..before.ctn_mp[container]
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_projection_at(post, c); } });
    assert_maps_equal!(after.thrd_mp, before.thrd_mp, t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
    });
    assert_seqs_equal!(after.cpu_arr == before.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); } });
    assert_maps_equal!(after.prc_mp, before.prc_mp, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
    });
    assert_maps_equal!(after.edp_mp, before.edp_mp, p => {
        if pre.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
    });
}

/// Freeing a 2M page of the write-held table `table` to its owner `owner`'s 2M allocator `allc_ptr`, whose quota grows by one while every window lock stays, grows the 2M quota of `owner`, which is `origin` or one of its ancestors.
pub proof fn kernel_page_freed_to_owner_quota_2m_implies_u_step(
    pre: &KernelK, post: &KernelK, table: RwLockPageTableRoot, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, origin: RwLockContainerPtr,
)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        container_allocator_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, pg_arr: post.pg_arr, allc_2m_mp: post.allc_2m_mp, ..*pre }),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks,
        post.pt_mp.unchanged_except(&pre.pt_mp, table) && post.pt_mp.spec_index(table).locking_thread() == pre.pt_mp.spec_index(table).locking_thread(),
        pre.ctn_mp.dom().contains(owner),
        pre.ctn_mp.dom().contains(origin),
        owner == origin || pre.ctn_mp.spec_index(origin).view().uppertree_seq.view().contains(owner),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_2m == allc_ptr,
        pre.allc_2m_mp.dom().contains(allc_ptr),
        post.allc_2m_mp.dom() == pre.allc_2m_mp.dom(),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_2m_mp.spec_index(a)]
            pre.allc_2m_mp.dom().contains(a) && a != allc_ptr ==> post.allc_2m_mp.spec_index(a).quota.view().view() == pre.allc_2m_mp.spec_index(a).quota.view().view(),
        post.allc_2m_mp.spec_index(allc_ptr).quota.view().view() == pre.allc_2m_mp.spec_index(allc_ptr).quota.view().view() + 1,
    ensures
        kernel_u_container_quota_2m_increased(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), origin),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    let mid = KernelK { allc_2m_mp: pre.allc_2m_mp, ..*post };
    assert(kernel_container_nonlock_fields_and_quotas_unchanged(pre, &mid)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
    kernel_endpoint_nonlock_fields_unchanged_for_equal(pre.edp_mp, mid.edp_mp);
    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(pre, &mid)) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
    kernel_lock_states_unchanged_except_tables_of_implies_u_eq(pre, &mid, None);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, owner);
    assert(kernel_container_quota_2m_changed(&mid, post, owner, 1)) by { reveal(kernel_container_quota_2m_changed); reveal(kernel_thread_nonlock_fields_unchanged); reveal(container_allocator_wf); };
    kernel_container_quota_2m_changed_implies_u_step(&mid, post, owner, 1);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_container_projection_at(pre, origin);
    let changed = a.ctn_mp.dom().filter(|c: RwLockContainerPtr| a.ctn_mp[c] != b.ctn_mp[c]);
    assert(kernel_u_container_quota_2m_increased(a, b, origin)) by {
        reveal(kernel_u_container_quota_2m_increased);
        assert(changed =~= set![owner]);
        assert(b.ctn_mp.dom() == a.ctn_mp.dom());
    };
}


impl KernelK {
    /// Records the step that returns `delta` 2M quota to `ctn_ptr`, an ancestor of `origin` or `origin` itself.
    pub proof fn kernel_step_boundary_container_quota_2m_changed(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps, ctn_ptr: RwLockContainerPtr, delta: int, origin: RwLockContainerPtr)
        requires
            old(self).inv(),
            delta > 0,
            kernel_container_quota_2m_changed(&old(steps).snapshot_k(), old(self), ctn_ptr, delta),
            old(steps).snapshot_k().ctn_mp.dom().contains(origin),
            ctn_ptr == origin || old(steps).snapshot_k().ctn_mp.spec_index(origin).view().uppertree_seq.view().contains(ctn_ptr),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            kernel_u_container_quota_2m_increased(old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(self)), origin),
            old(steps).snapshot_u().ctn_mp.dom().contains(ctn_ptr),
            kernel_k_to_kernel_u(*old(self)).ctn_mp[ctn_ptr].quota_2m as int == old(steps).snapshot_u().ctn_mp[ctn_ptr].quota_2m as int + delta,
            final(steps).view() == old(steps).view().push(KernelStep { old_u: old(steps).snapshot_u(), new_u: kernel_k_to_kernel_u(*old(self)) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            kernel_k_to_kernel_u(*old(self)) == (KernelU { ctn_mp: old(steps).snapshot_u().ctn_mp.insert(ctn_ptr, ContainerU {
                quota_2m: (old(steps).snapshot_u().ctn_mp[ctn_ptr].quota_2m as int + delta) as usize,
                ..old(steps).snapshot_u().ctn_mp[ctn_ptr]
            }), ..old(steps).snapshot_u() }),
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) ==> {
                let owner = old(self).thrd_mp.spec_index(t).view().owning_ctn;
                &&& old(self).ctn_mp.dom().contains(owner)
                &&& final(self).ctn_mp.spec_index(owner).view().uppertree_seq == old(self).ctn_mp.spec_index(owner).view().uppertree_seq
            },
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Acquire,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
    {
        use_type_invariant(&*steps);
        assert(steps.snapshot_u().ctn_mp.dom().contains(ctn_ptr)
            && kernel_k_to_kernel_u(*self).ctn_mp[ctn_ptr].quota_2m as int == steps.snapshot_u().ctn_mp[ctn_ptr].quota_2m as int + delta
            && kernel_k_to_kernel_u(*self) != steps.snapshot_u() && kernel_k_to_kernel_u(*self) == (KernelU {
                ctn_mp: steps.snapshot_u().ctn_mp.insert(ctn_ptr, ContainerU {
                    quota_2m: (steps.snapshot_u().ctn_mp[ctn_ptr].quota_2m as int + delta) as usize, ..steps.snapshot_u().ctn_mp[ctn_ptr]
                }), ..steps.snapshot_u()
            })) by { kernel_container_quota_2m_changed_implies_u_step(&steps.snapshot_k(), &*self, ctn_ptr, delta); };
        assert(kernel_u_container_quota_2m_increased(steps.snapshot_u(), kernel_k_to_kernel_u(*self), origin)) by {
            reveal(kernel_u_container_quota_2m_increased);
            kernel_container_ancestry_projection_at(&steps.snapshot_k(), origin);
            let pre = steps.snapshot_u();
            let post = kernel_k_to_kernel_u(*self);
            assert_sets_equal!(pre.ctn_mp.dom().filter(|c: RwLockContainerPtr| pre.ctn_mp[c] != post.ctn_mp[c]), set![ctn_ptr]);
            assert_sets_equal!(post.ctn_mp.dom(), pre.ctn_mp.dom());
        };
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
        old(self).thrd_mp.typed_lock_map_aligned_held_in_dom(old(lctx).thread_lock_map(), old(lctx).thread_id()); reveal(container_thread_wf);
    }
}
}
