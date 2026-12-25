use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;

verus! {
/// Changing only the lock modes of cpu `cpu_id` and of container `ctn_ptr`, to `mode`, the cpu's running state, and the
/// container's recorded owner projects to those two entries' updates.
pub proof fn kernel_cpu_and_container_lock_modes_changed_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, mode: LockStateU)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.ctn_mp.dom().contains(ctn_ptr),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ctn_mp: post.ctn_mp, ..*pre }),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr),
        post.cpu_arr.spec_index(cpu_id).value.lock_state_u() == mode,
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        post.ctn_mp.spec_index(ctn_ptr).lock_state_u() == mode,
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_arr[cpu_id as int] }),
                ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU {
                    lock_state: mode, write_owner: if mode is WriteLocked { post.ctn_mp.spec_index(ctn_ptr).write_owner_u() } else { None }, ..old_u.ctn_mp[ctn_ptr]
                }),
                ..old_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_lock_mode_changed_implies_u_cpu_array(pre, post, cpu_id, mode);
    kernel_container_lock_mode_changed_implies_u_container_map(pre, post, Some(ctn_ptr), mode, None);
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    assert(cpu_tlb_to_u(*pre) == cpu_tlb_to_u(*post)) by { reveal(kernel_cpu_nonlock_fields_unchanged); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); };
    assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, kernel_k_to_kernel_u(*pre).thrd_mp, t => {
        if pre.thrd_mp.dom().contains(t) { thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t); kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
    });
}

/// Write-locking the unlocked cpu and its unlocked, live container for the running process's depth, with the cpu entering its
/// kernel step and nothing else changed, is the container lock step, after which both are held by the cpu.
pub proof fn kernel_cpu_and_container_write_locked_implies_container_lock_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.ctn_mp.dom().contains(ctn_ptr),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        pre.cpu_op.view().view().len() == NUM_CPUS,
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ctn_mp: post.ctn_mp, ..*pre }),
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        pre.cpu_op.view().view()[cpu_id as int] is Trap,
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr),
        pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        post.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
        post.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        ({
            let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& cpu.state is Running
            &&& cpu.owning_ctn == ctn_ptr
            &&& cpu.current_prc is Some
            &&& pre.prc_mp.dom().contains(cpu.current_prc->Some_0)
            &&& post.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(pre.prc_mp.spec_index(cpu.current_prc->Some_0).view_rodata().view().depth))
        }),
        !pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        !pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        kernel_cpu_thread_not_wlocked(pre, cpu_id),
    ensures
        container_lock_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        container_lock_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
        cpu_and_container_held(kernel_k_to_kernel_u(*post), cpu_id),
{
    let prc_ptr = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_prc->Some_0;
    kernel_cpu_and_container_lock_modes_changed_implies_u_step(pre, post, cpu_id, ctn_ptr, LockStateU::WriteLocked { writer: cpu_id });
    kernel_cpu_projection_at(pre, cpu_id); kernel_cpu_projection_at(post, cpu_id); kernel_container_projection_at(pre, ctn_ptr); kernel_container_projection_at(post, ctn_ptr);
    kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(post, prc_ptr);
    kernel_cpu_thread_not_wlocked_implies_u(pre, cpu_id);
    reveal(kernel_cpu_nonlock_fields_unchanged); reveal(container_lock_step_pre); reveal(container_lock_step);
}

/// Releasing the cpu and its container, both write-held by the cpu for the running process's depth, with the cpu leaving its
/// kernel step and nothing else changed, gives the state with both unlocked.
pub proof fn kernel_cpu_and_container_released_implies_u_unlocked(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.ctn_mp.dom().contains(ctn_ptr),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        pre.cpu_op.view().view().len() == NUM_CPUS,
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ctn_mp: post.ctn_mp, ..*pre }),
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(pre.cpu_arr.spec_index(cpu_id).value.view().view().state)),
        pre.cpu_op.view().view()[cpu_id as int] is InStep,
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr),
        pre.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        post.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        post.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        ({
            let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& cpu.owning_ctn == ctn_ptr
            &&& cpu.current_prc is Some
            &&& pre.prc_mp.dom().contains(cpu.current_prc->Some_0)
            &&& pre.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(pre.prc_mp.spec_index(cpu.current_prc->Some_0).view_rodata().view().depth))
        }),
    ensures
        cpu_and_container_held(kernel_k_to_kernel_u(*pre), cpu_id),
        kernel_k_to_kernel_u(*post) == cpu_and_container_unlocked(kernel_k_to_kernel_u(*pre), cpu_id),
{
    let prc_ptr = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_prc->Some_0;
    kernel_cpu_and_container_lock_modes_changed_implies_u_step(pre, post, cpu_id, ctn_ptr, LockStateU::Unlocked);
    kernel_cpu_projection_at(pre, cpu_id); kernel_container_projection_at(pre, ctn_ptr); kernel_process_projection_at(pre, prc_ptr);
}

/// The thread cpu `cpu_id` runs on `k`, if any, is not write-locked by the cpu.
#[verifier::opaque]
pub open spec fn kernel_cpu_thread_not_wlocked(k: &KernelK, cpu_id: CpuId) -> bool {
    let t = k.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd;
    t is Some && k.thrd_mp.dom().contains(t->Some_0) ==> k.thrd_mp.spec_index(t->Some_0).lock_state_u() != (LockStateU::WriteLocked { writer: cpu_id })
}

/// A local context that holds no thread lock on `k` leaves its cpu's running thread not write-locked by the cpu.
pub proof fn lctx_no_thread_locks_implies_cpu_thread_not_wlocked(k: &KernelK, lctx: &LocalContext)
    requires
        typed_lock_maps_aligned(k, lctx),
        lctx.thread_lock_map().dom().is_empty(),
    ensures kernel_cpu_thread_not_wlocked(k, lctx.cpu_id()),
{
    reveal(kernel_cpu_thread_not_wlocked);
    let t = k.cpu_arr.spec_index(lctx.cpu_id()).value.view().view().current_thrd;
    if t is Some && k.thrd_mp.dom().contains(t->Some_0) {
        k.thrd_mp.typed_lock_map_aligned_locked_at(lctx.thread_lock_map(), lctx.thread_id(), t->Some_0);
        assert(!lctx.thread_lock_map().dom().contains(t->Some_0));
    }
}

/// K->U: the running thread of cpu `cpu_id`, if not write-locked by the cpu on `k`, is not in the user view either.
pub proof fn kernel_cpu_thread_not_wlocked_implies_u(k: &KernelK, cpu_id: CpuId)
    requires
        index_valid(NUM_CPUS, cpu_id),
        kernel_cpu_thread_not_wlocked(k, cpu_id),
    ensures cpu_thread_not_held(kernel_k_to_kernel_u(*k), cpu_id),
{
    reveal(kernel_cpu_thread_not_wlocked);
    let t = k.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd;
    kernel_cpu_projection_at(k, cpu_id);
    if t is Some && k.thrd_mp.dom().contains(t->Some_0) { kernel_thread_projection_at(k, t->Some_0); }
    else if t is Some { kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(k); }
}

/// A state with the same thread map and the same running thread of cpu `cpu_id` keeps that thread not write-locked by the cpu.
pub proof fn kernel_cpu_thread_not_wlocked_kept(k1: &KernelK, k2: &KernelK, cpu_id: CpuId)
    requires
        kernel_cpu_thread_not_wlocked(k1, cpu_id),
        k2.thrd_mp == k1.thrd_mp,
        k2.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd == k1.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd,
    ensures kernel_cpu_thread_not_wlocked(k2, cpu_id),
{ reveal(kernel_cpu_thread_not_wlocked); }

/// Releasing the cpu and its container, both write-held by the cpu, the container under a recorded owner, with the cpu leaving
/// its kernel step and nothing else changed, is the container release step.
pub proof fn kernel_cpu_and_container_released_implies_container_release_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.ctn_mp.dom().contains(ctn_ptr),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        pre.cpu_op.view().view().len() == NUM_CPUS,
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ctn_mp: post.ctn_mp, ..*pre }),
        post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(pre.cpu_arr.spec_index(cpu_id).value.view().view().state)),
        pre.cpu_op.view().view()[cpu_id as int] is InStep || pre.cpu_op.view().view()[cpu_id as int] is Idle,
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr),
        pre.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        post.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        post.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn == ctn_ptr,
        pre.ctn_mp.spec_index(ctn_ptr).write_owner_u() is Some,
        kernel_cpu_thread_not_wlocked(pre, cpu_id),
    ensures
        container_release_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        container_release_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
{
    kernel_cpu_and_container_lock_modes_changed_implies_u_step(pre, post, cpu_id, ctn_ptr, LockStateU::Unlocked);
    kernel_cpu_projection_at(pre, cpu_id); kernel_container_projection_at(pre, ctn_ptr);
    kernel_cpu_thread_not_wlocked_implies_u(pre, cpu_id);
    reveal(container_release_step_pre); reveal(container_release_step);
}

impl KernelSteps {
    /// Ends the section that released cpu `cpu_id` and its container `ctn_ptr`, both write-held by the cpu since the previous
    /// step (the cpu possibly gone Idle), with every other user-visible lock mode and every non-lock field as at the section's
    /// start, and no thread lock left: the container release step.
    pub proof fn end_kernel_step_container_released(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.cpu_id() == cpu_id,
            typed_lock_maps_aligned(krnl, lctx),
            lctx.thread_lock_map().dom().is_empty(),
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            old(self).snapshot_k().inv(),
            index_valid(NUM_CPUS, cpu_id),
            old(self).snapshot_k().ctn_mp.dom().contains(ctn_ptr),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(self).snapshot_k(), krnl),
            kernel_endpoint_nonlock_fields_unchanged(old(self).snapshot_k().edp_mp, krnl.edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(self).snapshot_k(), krnl),
            krnl.irt.view().owners() == old(self).snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == old(self).snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == old(self).snapshot_k().cpu_tlb.view(),
            krnl.iommu_tlb.view() == old(self).snapshot_k().iommu_tlb.view(),
            krnl.cpu_op.view().view() == old(self).snapshot_k().cpu_op.view().view().update(cpu_id as int,
                cpu_op_after_step(old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().state)),
            old(self).snapshot_k().cpu_op.view().view()[cpu_id as int] is InStep || old(self).snapshot_k().cpu_op.view().view()[cpu_id as int] is Idle,
            krnl.cpu_arr.entries_unchanged_except(&old(self).snapshot_k().cpu_arr, cpu_id),
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
            krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            krnl.ctn_mp.unchanged_except(&old(self).snapshot_k().ctn_mp, ctn_ptr),
            krnl.ctn_mp.spec_index(ctn_ptr).view() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_rodata() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_rodata(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_ghost() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_ghost(),
            krnl.ctn_mp.spec_index(ctn_ptr).being_killed() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).being_killed(),
            old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
            krnl.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn == ctn_ptr,
            old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).write_owner_u() is Some,
            forall|p: RwLockProcessPtr| #![trigger krnl.prc_mp.spec_index(p)]
                krnl.prc_mp.dom().contains(p) && old(self).snapshot_k().prc_mp.dom().contains(p)
                    ==> krnl.prc_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().prc_mp.spec_index(p).lock_state_u(),
            forall|p: RwLockPageTableRoot| #![trigger krnl.pt_mp.spec_index(p)]
                krnl.pt_mp.dom().contains(p) && old(self).snapshot_k().pt_mp.dom().contains(p) ==> {
                    &&& krnl.pt_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().pt_mp.spec_index(p).lock_state_u()
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).lower.pt_window_locks
                        == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).lower.pt_window_locks
                },
            forall|p: RwLockPageTableRoot| #![trigger krnl.it_mp.spec_index(p)]
                krnl.it_mp.dom().contains(p) && old(self).snapshot_k().it_mp.dom().contains(p) ==> krnl.it_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().it_mp.spec_index(p).lock_state_u(),
            forall|p: RwLockThreadPtr| #![trigger krnl.thrd_mp.spec_index(p)]
                krnl.thrd_mp.dom().contains(p) && old(self).snapshot_k().thrd_mp.dom().contains(p)
                    ==> krnl.thrd_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().thrd_mp.spec_index(p).lock_state_u(),
            forall|p: RwLockEndpointPtr| #![trigger krnl.edp_mp.spec_index(p)]
                krnl.edp_mp.dom().contains(p) && old(self).snapshot_k().edp_mp.dom().contains(p)
                    ==> krnl.edp_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().edp_mp.spec_index(p).lock_state_u(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            container_release_step_pre(old(self).snapshot_u(), cpu_id),
            container_release_step(old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        let snap = self.snapshot_k();
        let mid = KernelK { cpu_arr: krnl.cpu_arr, cpu_op: krnl.cpu_op, ctn_mp: krnl.ctn_mp, ..snap };
        assert(kernel_cpu_nonlock_fields_unchanged(snap.cpu_arr, mid.cpu_arr) && kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &mid)) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
        };
        assert(kernel_cpu_thread_not_wlocked(&snap, cpu_id)) by {
            lctx_no_thread_locks_implies_cpu_thread_not_wlocked(krnl, lctx); reveal(kernel_cpu_thread_not_wlocked);
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
            let t = snap.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd;
            if t is Some && snap.thrd_mp.dom().contains(t->Some_0) { assert(krnl.thrd_mp.dom().contains(t->Some_0)); }
        };
        kernel_cpu_and_container_released_implies_container_release_step(&snap, &mid, cpu_id, ctn_ptr);
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, krnl) && kernel_container_nonlock_fields_and_quotas_unchanged(&mid, krnl)) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
        };
        kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&mid, krnl);
        kernel_cpu_projection_at(&snap, cpu_id); kernel_cpu_projection_at(krnl, cpu_id);
        self.end_kernel_step_raw(krnl, lctx);
    }
}
} // verus!
