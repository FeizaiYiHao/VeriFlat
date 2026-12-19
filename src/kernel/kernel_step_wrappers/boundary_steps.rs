use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_sets_equal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::boundary::{kernel_process_added_implies_u_neq, kernel_thread_quota_4k_changed_implies_u_neq};

verus! {
impl KernelK {
    pub proof fn kernel_step_boundary_nonlock_fields_unchanged(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps)
        requires
            old(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(self).edp_mp),
            old(self).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(self).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(self).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(self).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            final(lctx).lock_phase() is Acquire,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(self))),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) ==> {
                let owner = old(self).thrd_mp.spec_index(t).view().owning_ctn;
                &&& old(self).ctn_mp.dom().contains(owner)
                &&& final(self).ctn_mp.spec_index(owner).view().uppertree_seq == old(self).ctn_mp.spec_index(owner).view().uppertree_seq
            },
    {
        use_type_invariant(&*steps);
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        old(self).thrd_mp.typed_lock_map_aligned_held_in_dom(old(lctx).thread_lock_map(), old(lctx).thread_id());
        reveal(container_thread_wf);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
    }

    pub proof fn kernel_step_boundary_container_quota_4k_changed(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps, ctn_ptr: RwLockContainerPtr, delta: int, origin: RwLockContainerPtr)
        requires
            old(self).inv(),
            delta > 0,
            kernel_container_quota_4k_changed(&old(steps).snapshot_k(), old(self), ctn_ptr, delta),
            old(steps).snapshot_k().ctn_mp.dom().contains(origin),
            ctn_ptr == origin || old(steps).snapshot_k().ctn_mp.spec_index(origin).view().uppertree_seq.view().contains(ctn_ptr),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            kernel_u_container_quota_4k_increased(old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(self)), origin),
            old(steps).snapshot_u().ctn_mp.dom().contains(ctn_ptr),
            kernel_k_to_kernel_u(*old(self)).ctn_mp[ctn_ptr].quota_4k as int == old(steps).snapshot_u().ctn_mp[ctn_ptr].quota_4k as int + delta,
            final(steps).view() == old(steps).view().push(KernelStep { old_u: old(steps).snapshot_u(), new_u: kernel_k_to_kernel_u(*old(self)) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            kernel_k_to_kernel_u(*old(self)) == (KernelU { ctn_mp: old(steps).snapshot_u().ctn_mp.insert(ctn_ptr, ContainerU {
                quota_4k: (old(steps).snapshot_u().ctn_mp[ctn_ptr].quota_4k as int + delta) as usize,
                ..old(steps).snapshot_u().ctn_mp[ctn_ptr]
            }), ..old(steps).snapshot_u() }),
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) ==> {
                let owner = old(self).thrd_mp.spec_index(t).view().owning_ctn;
                &&& old(self).ctn_mp.dom().contains(owner)
                &&& final(self).ctn_mp.spec_index(owner).view().uppertree_seq == old(self).ctn_mp.spec_index(owner).view().uppertree_seq
            },
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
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
            && kernel_k_to_kernel_u(*self).ctn_mp[ctn_ptr].quota_4k as int == steps.snapshot_u().ctn_mp[ctn_ptr].quota_4k as int + delta
            && kernel_k_to_kernel_u(*self) != steps.snapshot_u() && kernel_k_to_kernel_u(*self) == (KernelU {
                ctn_mp: steps.snapshot_u().ctn_mp.insert(ctn_ptr, ContainerU {
                    quota_4k: (steps.snapshot_u().ctn_mp[ctn_ptr].quota_4k as int + delta) as usize, ..steps.snapshot_u().ctn_mp[ctn_ptr]
                }), ..steps.snapshot_u()
            })) by { kernel_container_quota_4k_changed_implies_u_step(&steps.snapshot_k(), &*self, ctn_ptr, delta); };
        assert(kernel_u_container_quota_4k_increased(steps.snapshot_u(), kernel_k_to_kernel_u(*self), origin)) by {
            reveal(kernel_u_container_quota_4k_increased);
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

    pub proof fn kernel_step_boundary_thread_quota_4k_changed(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps, thrd_ptr: RwLockThreadPtr, delta: int)
        requires
            old(self).inv(),
            delta != 0,
            kernel_thread_quota_4k_changed(&old(steps).snapshot_k(), old(self), thrd_ptr, delta),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            final(lctx).lock_phase() is Acquire,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: old(steps).snapshot_u(), new_u: kernel_k_to_kernel_u(*old(self)) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
    {
        use_type_invariant(&*steps);
        kernel_thread_quota_4k_changed_implies_u_neq(&steps.snapshot_k(), &*self, thrd_ptr, delta);
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
    }

    pub proof fn kernel_step_boundary_thread_syscall_progress_changed(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps, thrd_ptr: RwLockThreadPtr)
        requires
            old(self).inv(),
            old(steps).snapshot_k().thrd_mp.dom().contains(thrd_ptr),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() != old(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            final(lctx).lock_phase() is Acquire,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: old(steps).snapshot_u(), new_u: kernel_k_to_kernel_u(*old(self)) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
    {
        use_type_invariant(&*steps);
        steps.end_kernel_step_thread_syscall_progress_changed(&*self, &*lctx, thrd_ptr);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
    }

    /// Records the section that changed both the complete and the business projection.
    pub proof fn kernel_step_boundary_user_view_changed(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps)
        requires
            old(self).inv(),
            kernel_k_to_kernel_u(old(steps).snapshot_k()) != kernel_k_to_kernel_u(*old(self)),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            final(lctx).lock_phase() is Acquire,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            forall|thrd_ptr: RwLockThreadPtr|
                #![trigger old(lctx).thread_lock_map().dom().contains(thrd_ptr)]
                #![trigger final(self).thrd_mp.dom().contains(thrd_ptr)]
                old(lctx).thread_lock_map().dom().contains(thrd_ptr) ==> {
                    &&& final(self).thrd_mp.dom().contains(thrd_ptr)
                    &&& final(self).thrd_mp.lock_id_by_key(thrd_ptr) == old(self).thrd_mp.lock_id_by_key(thrd_ptr)
                    &&& final(self).thrd_mp.spec_index(thrd_ptr).view_lock() == old(self).thrd_mp.spec_index(thrd_ptr).view_lock()
                    &&& final(self).thrd_mp.spec_index(thrd_ptr).is_init() == old(self).thrd_mp.spec_index(thrd_ptr).is_init()
                    &&& final(self).thrd_mp.spec_index(thrd_ptr).view_rodata() == old(self).thrd_mp.spec_index(thrd_ptr).view_rodata()
                    &&& final(self).thrd_mp.spec_index(thrd_ptr).view() == old(self).thrd_mp.spec_index(thrd_ptr).view()
                    &&& final(self).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(self).thrd_mp.spec_index(thrd_ptr).locking_thread()
                    &&& final(self).thrd_mp.spec_index(thrd_ptr).control() == old(self).thrd_mp.spec_index(thrd_ptr).control()
                },
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: old(steps).snapshot_u(), new_u: kernel_k_to_kernel_u(*old(self)) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
    {
        use_type_invariant(&*steps);
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        kernel_step_boundary_framing_implies_held_lock_ids_unchanged(*old(self), *self, *old(lctx));
        reveal(LockedMap::typed_lock_map_aligned);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
    }

    /// Records the section that left the complete projection unchanged, whatever K changed: no step.
    pub proof fn kernel_step_boundary_user_view_unchanged(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps)
        requires
            old(self).inv(),
            kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*old(self)),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            final(lctx).lock_phase() is Acquire,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).view() == old(steps).view(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) ==> {
                let owner = old(self).thrd_mp.spec_index(t).view().owning_ctn;
                &&& old(self).ctn_mp.dom().contains(owner)
                &&& final(self).ctn_mp.spec_index(owner).view().uppertree_seq == old(self).ctn_mp.spec_index(owner).view().uppertree_seq
            },
    {
        use_type_invariant(&*steps);
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        old(self).thrd_mp.typed_lock_map_aligned_held_in_dom(old(lctx).thread_lock_map(), old(lctx).thread_id());
        reveal(container_thread_wf);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
    }

    #[verifier::spinoff_prover]
    pub proof fn kernel_step_boundary_thread_state_changed(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps, thrd_ptr: RwLockThreadPtr, old_state: ThreadState, new_state: ThreadState)
        requires
            old(self).inv(),
            kernel_thread_state_changed(&old(steps).snapshot_k(), old(self), thrd_ptr),
            old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().state == old_state,
            old(self).thrd_mp.spec_index(thrd_ptr).view().state == new_state,
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom().contains(thrd_ptr),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            final(lctx).lock_phase() is Acquire,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(self))),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
    {
        use_type_invariant(&*steps);
        assert(steps.snapshot_k().thrd_mp.dom().contains(thrd_ptr) && old(self).thrd_mp.dom().contains(thrd_ptr)) by { reveal(kernel_thread_state_changed); };
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
    }

    pub proof fn kernel_step_boundary_process_added(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps, prc_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr)
        requires
            old(self).inv(),
            kernel_process_added(&old(steps).snapshot_k(), old(self), prc_ptr),
            !old(self).prc_mp.spec_index(prc_ptr).view().zombie,
            old(self).thrd_mp.dom().contains(current_thrd_ptr),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().contains(prc_ptr),
            old(lctx).thread_lock_map().dom().contains(current_thrd_ptr),
            typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), old(self).prc_mp.spec_index(prc_ptr).view().pt_ptr, TypedLockMode::Write),
            {
                let iommu_table = old(self).prc_mp.spec_index(prc_ptr).view().it_ptr;
                ||| iommu_table is None
                ||| iommu_table is Some && old(lctx).iommu_table_lock_map().dom().contains(iommu_table.unwrap())
            },
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            final(lctx).lock_phase() is Acquire,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: old(steps).snapshot_u(), new_u: kernel_k_to_kernel_u(*old(self)) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
    {
        use_type_invariant(&*steps);
        assert(old(self).prc_mp.dom().contains(prc_ptr)) by { reveal(kernel_process_added); };
        kernel_process_added_implies_u_neq(&steps.snapshot_k(), &*self, prc_ptr);
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        let pagetable = old(self).prc_mp.spec_index(prc_ptr).view().pt_ptr;
        old(self).pt_mp.typed_lock_map_aligned_write_at(old(lctx).pagetable_lock_map(), old(lctx).thread_id(), pagetable);
        pagetable_lower_backup_wf_at(old(self).pt_mp, old(self).pt_lower.view(), pagetable); pagetable_lower_backup_wf_at(self.pt_mp, self.pt_lower.view(), pagetable);
        let iommu_table = old(self).prc_mp.spec_index(prc_ptr).view().it_ptr;
        if iommu_table is Some {
            assert(old(self).it_mp.dom().contains(iommu_table.unwrap())) by { process_iommu_table_wf_process_at(old(self).prc_mp, old(self).it_mp, prc_ptr); };
        }
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
    }

    /// Records the section that changed `va` of `prc_ptr`'s pagetable when the tables are held in either mode: the
    /// changed table is write-held or its window around `va` is held. Only the held windows of the stable table keep
    /// their 4K mappings, and this cpu keeps its hold on the stable table: the same write hold, or a read hold among readers
    /// that other cpus may change across the boundary.
    pub proof fn kernel_step_boundary_process_4k_mapping_changed_windowed(
        tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps, prc_ptr: RwLockProcessPtr,
        pagetable_ptr: RwLockPageTableRoot, va: VAddr, stable_prc_ptr: RwLockProcessPtr, stable_pagetable_ptr: RwLockPageTableRoot,
        stable_thrd_ptr: RwLockThreadPtr, stable_owner_thrd_ptr: RwLockThreadPtr,
    )
        requires
            old(self).inv(),
            kernel_process_4k_mapping_changed(&old(steps).snapshot_k(), old(self), prc_ptr, pagetable_ptr, va),
            old(self).thrd_mp.dom().contains(stable_thrd_ptr),
            old(lctx).lock_phase() is Release,
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(self).prc_mp.dom().contains(stable_prc_ptr),
            old(self).prc_mp.spec_index(stable_prc_ptr).view().pt_ptr == stable_pagetable_ptr,
            old(lctx).pagetable_lock_map().dom().contains(stable_pagetable_ptr),
            old(lctx).pagetable_lock_map().dom().contains(pagetable_ptr),
            typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write) || old(lctx).pagetable_window_lock_map().dom().contains((pagetable_ptr, window_of(va))),
            old(lctx).thread_lock_map().dom().contains(stable_thrd_ptr),
            old(lctx).thread_lock_map().dom().contains(stable_owner_thrd_ptr),
            old(self).thrd_mp.dom().contains(stable_owner_thrd_ptr),
            old(self).thrd_mp.spec_index(stable_owner_thrd_ptr).view().owning_prc == stable_prc_ptr,
            !thread_is_dangling(old(self).thrd_mp.spec_index(stable_owner_thrd_ptr)),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) && (old(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep || old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None)
                ==> final(self).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep && final(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().kernel_call_perm() is None,
            final(lctx).lock_phase() is Acquire,
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            forall|p: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(p)] typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), p, TypedLockMode::Write)
                ==> whole_pagetable(final(self).pt_mp, final(self).pt_lower.view(), p) == whole_pagetable(old(self).pt_mp, old(self).pt_lower.view(), p),
            typed_lock_maps_aligned(final(self), final(lctx)),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: old(steps).snapshot_u(), new_u: kernel_k_to_kernel_u(*old(self)) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_steps_prefix_unchanged(old(steps).view(), final(steps).view()),
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(self)),
            final(steps).view().last().new_u.prc_mp.dom().contains(stable_prc_ptr) && final(steps).view().last().new_u.prc_mp.spec_index(stable_prc_ptr).pt is Some,
            kernel_k_to_kernel_u(*final(self)).prc_mp.dom().contains(stable_prc_ptr) && kernel_k_to_kernel_u(*final(self)).prc_mp.spec_index(stable_prc_ptr).pt is Some,
            ({
                let recorded = final(steps).view().last().new_u.prc_mp.spec_index(stable_prc_ptr).pt->Some_0.lock_state;
                let current = kernel_k_to_kernel_u(*final(self)).prc_mp.spec_index(stable_prc_ptr).pt->Some_0.lock_state;
                if typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), stable_pagetable_ptr, TypedLockMode::Write) {
                    &&& recorded == (LockStateU::WriteLocked { writer: old(lctx).cpu_id() })
                    &&& current == (LockStateU::WriteLocked { writer: old(lctx).cpu_id() })
                } else {
                    &&& recorded.read_held_by(old(lctx).cpu_id())
                    &&& current.read_held_by(old(lctx).cpu_id())
                }
            }),
    {
        use_type_invariant(&*steps);
        assert(old(self).prc_mp.dom().contains(prc_ptr) && !old(self).prc_mp.spec_index(prc_ptr).view().zombie && old(self).prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr) by { reveal(kernel_process_4k_mapping_changed); };
        kernel_process_4k_mapping_changed_implies_u_neq(&steps.snapshot_k(), &*self, prc_ptr, pagetable_ptr, va);
        assert(!self.prc_mp.spec_index(stable_prc_ptr).view().zombie) by { process_thread_wf_thread_at(self.prc_mp, self.thrd_mp, stable_owner_thrd_ptr); };
        steps.end_kernel_step_raw(&*self, &*lctx);
        self.kernel_step_boundary_raw(lctx, steps);
        use_type_invariant(&*steps);
        reveal(LockedMap::typed_lock_map_aligned);
        assert(!self.prc_mp.spec_index(stable_prc_ptr).view().zombie) by { process_thread_wf_thread_at(self.prc_mp, self.thrd_mp, stable_owner_thrd_ptr); };
        if typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write) {
            old(self).pt_mp.typed_lock_map_aligned_write_at(old(lctx).pagetable_lock_map(), old(lctx).thread_id(), pagetable_ptr);
            pagetable_lower_backup_wf_at(old(self).pt_mp, old(self).pt_lower.view(), pagetable_ptr); pagetable_lower_backup_wf_at(self.pt_mp, self.pt_lower.view(), pagetable_ptr);
        }
        if typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), stable_pagetable_ptr, TypedLockMode::Write) {
            old(self).pt_mp.typed_lock_map_aligned_write_at(old(lctx).pagetable_lock_map(), old(lctx).thread_id(), stable_pagetable_ptr);
        } else {
            old(self).pt_mp.typed_lock_map_aligned_read_at(old(lctx).pagetable_lock_map(), old(lctx).thread_id(), stable_pagetable_ptr);
        }
        process_pagetable_wf_process_at(old(self).prc_mp, old(self).pt_mp, stable_prc_ptr); process_pagetable_wf_process_at(self.prc_mp, self.pt_mp, stable_prc_ptr);
        kernel_process_projection_at(old(self), stable_prc_ptr); kernel_process_projection_at(&*self, stable_prc_ptr);
        kernel_held_pagetable_windows_unchanged_implies_u_window_mappings_eq(old(self), &*self, old(lctx), stable_prc_ptr, stable_pagetable_ptr);
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*self);
        if old(lctx).cpu_lock_map().dom().contains(old(lctx).cpu_id()) { cpu_op_wf_at(old(self).cpu_op.view().view(), old(self).cpu_arr, old(lctx).cpu_id()); cpu_op_wf_at(self.cpu_op.view().view(), self.cpu_arr, old(lctx).cpu_id()); }
    }
}

/// Across a step boundary every container, process, thread, and page table `lctx` holds stays present with its lock id.
pub proof fn kernel_step_boundary_framing_implies_held_lock_ids_unchanged(pre: KernelK, post: KernelK, lctx: LocalContext)
    requires
        pre.inv(),
        typed_lock_maps_aligned(&pre, &lctx),
        kernel_step_boundary_framing(pre, post, lctx),
    ensures
        forall|c: RwLockContainerPtr| #![trigger lctx.container_lock_map().dom().contains(c)]
            lctx.container_lock_map().dom().contains(c) ==> {
                &&& post.ctn_mp.dom().contains(c)
                &&& post.ctn_mp.lock_id_by_key(c) == pre.ctn_mp.lock_id_by_key(c)
            },
        forall|p: RwLockProcessPtr| #![trigger lctx.process_lock_map().dom().contains(p)]
            lctx.process_lock_map().dom().contains(p) ==> {
                &&& post.prc_mp.dom().contains(p)
                &&& post.prc_mp.lock_id_by_key(p) == pre.prc_mp.lock_id_by_key(p)
            },
        forall|t: RwLockThreadPtr| #![trigger lctx.thread_lock_map().dom().contains(t)]
            lctx.thread_lock_map().dom().contains(t) ==> {
                &&& post.thrd_mp.dom().contains(t)
                &&& post.thrd_mp.lock_id_by_key(t) == pre.thrd_mp.lock_id_by_key(t)
            },
        forall|pt: RwLockPageTableRoot| #![trigger lctx.pagetable_lock_map().dom().contains(pt)]
            lctx.pagetable_lock_map().dom().contains(pt) ==> {
                &&& post.pt_mp.dom().contains(pt)
                &&& post.pt_mp.lock_id_by_key(pt) == pre.pt_mp.lock_id_by_key(pt)
            },
{
    reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key);
    container_objects_wf_implies_map_perms_wf(pre.ctn_mp); container_objects_wf_implies_map_perms_wf(post.ctn_mp);
    process_objects_wf_implies_map_perms_wf(pre.prc_mp); process_objects_wf_implies_map_perms_wf(post.prc_mp);
    thread_objects_wf_implies_map_perms_wf(pre.thrd_mp); thread_objects_wf_implies_map_perms_wf(post.thrd_mp);
    pagetable_objects_wf_implies_map_perms_wf(pre.pt_mp); pagetable_objects_wf_implies_map_perms_wf(post.pt_mp);
    pre.ctn_mp.typed_lock_map_aligned_held_in_dom(lctx.container_lock_map(), lctx.thread_id());
    pre.prc_mp.typed_lock_map_aligned_held_in_dom(lctx.process_lock_map(), lctx.thread_id());
    pre.thrd_mp.typed_lock_map_aligned_held_in_dom(lctx.thread_lock_map(), lctx.thread_id());
    pre.pt_mp.typed_lock_map_aligned_held_in_dom(lctx.pagetable_lock_map(), lctx.thread_id());
}

/// Across a step boundary a held remote cpu that ran a thread may trap, return to user mode, or divert to its idle loop once
/// marked; every other held cpu keeps its running state.
pub proof fn kernel_step_boundary_framing_implies_held_cpu_ops_unchanged(pre: KernelK, post: KernelK, lctx: LocalContext)
    requires
        pre.inv(),
        kernel_step_boundary_framing(pre, post, lctx),
    ensures
        forall|cpu_id: CpuId| #![trigger lctx.cpu_lock_map().dom().contains(cpu_id)]
            lctx.cpu_lock_map().dom().contains(cpu_id) ==> {
                let op = post.cpu_op.view().view().spec_index(cpu_id as int);
                if cpu_id != lctx.cpu_id() && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running {
                    op is User || op is Trap || (op is Idle && pre.cpu_arr.spec_index(cpu_id).view().being_killed())
                } else {
                    op == pre.cpu_op.view().view().spec_index(cpu_id as int)
                }
            },
{ reveal(cpu_op_wf); reveal(LockedArray::typed_lock_map_aligned); }
} // verus!
