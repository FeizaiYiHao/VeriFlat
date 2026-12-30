// Module group: `container_lock_step`, `container_lock_new_endpoint`, `container_lock_thread_exit`, `container_lock_kill_container`, `container_lock_new_container`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;

// ---- container_lock_step.rs ----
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

// ---- container_lock_new_endpoint.rs ----
verus! {
/// A cpu that write-holds itself and the container it runs in, the container for the depth of the process it runs, projects
/// to `cpu_and_container_held`.
pub proof fn kernel_cpu_and_container_held_implies_u_cpu_and_container_held(krnl: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        krnl.ctn_mp.dom().contains(ctn_ptr),
        krnl.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& cpu.owning_ctn == ctn_ptr
            &&& cpu.current_prc is Some
            &&& krnl.prc_mp.dom().contains(cpu.current_prc->Some_0)
            &&& krnl.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(krnl.prc_mp.spec_index(cpu.current_prc->Some_0).view_rodata().view().depth))
        }),
    ensures
        cpu_and_container_held(kernel_k_to_kernel_u(*krnl), cpu_id),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl); kernel_cpu_projection_at(krnl, cpu_id); kernel_container_projection_at(krnl, ctn_ptr);
    kernel_process_projection_at(krnl, krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_prc->Some_0);
}

/// Endpoint creation that releases the caller's process and thread while the cpu and the container stay held projects to
/// `kernel_u_new_endpoint_changed` from the snapshot with the process and the thread unlocked, which differs from the result.
pub proof fn kernel_new_endpoint_fields_and_process_thread_unlocks_implies_u_step(
    pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, edp_idx: EndpointIdx,
    new_edp_ptr: RwLockEndpointPtr,
)
    requires
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        pre.prc_mp.dom().contains(prc_ptr),
        kernel_new_endpoint_fields(pre, post, ctn_ptr, thrd_ptr, edp_idx, new_edp_ptr, None),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> {
            &&& post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread()
            &&& post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
        },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p)
                ==> if p == prc_ptr { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p)
                ==> if p == thrd_ptr { post.thrd_mp.spec_index(p).locking_thread() is None } else { post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)] pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread(),
        post.edp_mp.spec_index(new_edp_ptr).locking_thread() is None,
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread(),
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            kernel_u_new_endpoint_changed(KernelU {
                prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
                thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
                ..old_u
            }, kernel_k_to_kernel_u(*post), ctn_ptr, thrd_ptr, edp_idx, new_edp_ptr)
        }),
        kernel_k_to_kernel_u(*post).thrd_mp.spec_index(thrd_ptr).edp_descriptors[edp_idx as int] == Some(new_edp_ptr),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let mode = LockStateU::Unlocked;
    let pre_u = KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        ..old_u
    };
    let post_u = kernel_k_to_kernel_u(*post);
    reveal(kernel_new_endpoint_fields);
    if post.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(post, thrd_ptr); } if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(IommuRootTable::to_u); };
    assert(post_u.cpu_arr == pre_u.cpu_arr) by {
        assert_seqs_equal!(post_u.cpu_arr == old_u.cpu_arr, i => {
            if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(post, i as usize); kernel_cpu_projection_at(pre, i as usize); }
            reveal(kernel_cpu_nonlock_fields_unchanged);
        });
    };
    assert(post_u.ctn_mp == pre_u.ctn_mp.insert(ctn_ptr, ContainerU { owned_edps: pre_u.ctn_mp.spec_index(ctn_ptr).owned_edps.insert(new_edp_ptr), ..pre_u.ctn_mp.spec_index(ctn_ptr) })) by {
        assert_maps_equal!(post_u.ctn_mp,
            old_u.ctn_mp.insert(ctn_ptr, ContainerU { owned_edps: old_u.ctn_mp.spec_index(ctn_ptr).owned_edps.insert(new_edp_ptr), ..old_u.ctn_mp.spec_index(ctn_ptr) }), p => {
            if pre.ctn_mp.dom().contains(p) { kernel_container_projection_at(pre, p); } if post.ctn_mp.dom().contains(p) { kernel_container_projection_at(post, p); }
        });
    };
    kernel_new_endpoint_fields_and_unlocks_implies_u_process_map(pre, post, ctn_ptr, prc_ptr, thrd_ptr, edp_idx, new_edp_ptr);
    kernel_new_endpoint_fields_and_unlocks_implies_u_thread_map(pre, post, ctn_ptr, thrd_ptr, edp_idx, new_edp_ptr);
    kernel_new_endpoint_fields_and_unlocks_implies_u_endpoint_map(pre, post, ctn_ptr, thrd_ptr, edp_idx, new_edp_ptr);
    reveal(kernel_u_new_endpoint_changed);
    assert(cpu_tlb_to_u(*pre) == cpu_tlb_to_u(*post)) by { reveal(kernel_cpu_nonlock_fields_unchanged); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); };
    assert(!old_u.edp_mp.dom().contains(new_edp_ptr) && post_u.edp_mp.dom().contains(new_edp_ptr));
}
} // verus!

// ---- container_lock_thread_exit.rs ----
verus! {
/// A thread exit that keeps the exiting cpu write-held in its step projects that cpu, once released with its container
/// (`cpu_and_container_unlocked`), unlocked and idle.
proof fn kernel_thread_exit_fields_cpu_held_implies_u_cpu_array(pre: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool)
    requires kernel_thread_exit_fields(pre, post, cpu_id, thrd_ptr, flushed_default_pcid, true),
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let cpus = old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_arr[cpu_id as int] });
            cpu_and_container_unlocked(kernel_k_to_kernel_u(*post), cpu_id).cpu_arr
                == cpus.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..cpus[cpu_id as int] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let released = cpu_and_container_unlocked(kernel_k_to_kernel_u(*post), cpu_id);
    let cpus = old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_arr[cpu_id as int] });
    assert(index_valid(NUM_CPUS, cpu_id)) by { reveal(kernel_thread_exit_fields); };
    kernel_cpu_projection_at(post, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    assert_seqs_equal!(released.cpu_arr == cpus.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..cpus[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(post, i as usize); kernel_cpu_projection_at(pre, i as usize); }
        reveal(kernel_thread_exit_fields);
    });
}

/// The exit of the thread `thrd_ptr` of a container's root process `prc_ptr` that releases the process while the cpu and the
/// container `ctn_ptr` stay write-held by the cpu projects, once the cpu and the container are released
/// (`cpu_and_container_unlocked`), to `kernel_u_thread_exit_changed` from the snapshot with the cpu, the container, and the
/// process unlocked and the cpu on its trap path; the projection meets the container release step's precondition.
pub proof fn kernel_thread_exit_fields_and_process_unlock_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool,
)
    requires
        process_pcid_counter_wf(pre.ctn_mp, pre.prc_mp, pre.pcid_counters_mp),
        process_objects_wf(pre.prc_mp),
        pcid_counters_objects_wf(pre.pcid_counters_mp),
        container_pcid_allocator_wf(pre.ctn_mp, pre.pcid_allc_mp),
        pcid_allocator_pcid_counters_wf(pre.pcid_allc_mp, pre.pcid_counters_mp),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        kernel_thread_exit_fields(pre, post, cpu_id, thrd_ptr, flushed_default_pcid, true),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn == ctn_ptr,
        post.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> {
            &&& post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread()
            &&& post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
        },
        post.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        post.ctn_mp.spec_index(ctn_ptr).write_owner_u() is Some,
        post.prc_mp.spec_index(prc_ptr).locking_thread() is None,
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            kernel_u_thread_exit_changed(KernelU {
                cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: CpuOpState::Trap, ..old_u.cpu_arr[cpu_id as int] }),
                ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: mode, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }),
                prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
                ..old_u
            }, cpu_and_container_unlocked(kernel_k_to_kernel_u(*post), cpu_id), cpu_id, thrd_ptr, flushed_default_pcid)
        }),
        container_release_step_pre(kernel_k_to_kernel_u(*post), cpu_id),
        kernel_k_to_kernel_u(*post).cpu_arr[cpu_id as int].op is InStep,
        kernel_k_to_kernel_u(*post).ctn_mp[ctn_ptr].write_owner == kernel_k_to_kernel_u(*pre).ctn_mp[ctn_ptr].write_owner,
{
    assert(pre.prc_mp.dom().contains(prc_ptr) && !pre.prc_mp.spec_index(prc_ptr).view().zombie) by { reveal(kernel_thread_exit_fields); };
    process_pcid_counter_wf_implies_sole_live_holder_count(pre, prc_ptr);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let mode = LockStateU::Unlocked;
    let pre_u = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: CpuOpState::Trap, ..old_u.cpu_arr[cpu_id as int] }),
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: mode, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
        ..old_u
    };
    let post_u = kernel_k_to_kernel_u(*post);
    let released = cpu_and_container_unlocked(post_u, cpu_id);
    assert(pre.thrd_mp.dom().contains(thrd_ptr) && pre.ctn_mp.dom().contains(ctn_ptr) && post.ctn_mp.dom().contains(ctn_ptr) && index_valid(NUM_CPUS, cpu_id)
        && post_u.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr) by {
        reveal(kernel_thread_exit_fields); kernel_cpu_projection_at(pre, cpu_id); kernel_cpu_projection_at(post, cpu_id);
    };
    kernel_thread_projection_at(pre, thrd_ptr);
    kernel_process_projection_at(pre, prc_ptr);
    kernel_cpu_projection_at(post, cpu_id);
    kernel_container_projection_at(post, ctn_ptr);
    kernel_container_projection_at(pre, ctn_ptr);
    assert(post.cpu_op.view().view()[cpu_id as int] is InStep) by { reveal(kernel_thread_exit_fields); };
    assert(post.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd is None) by { reveal(kernel_thread_exit_fields); };
    assert(container_release_step_pre(post_u, cpu_id)) by { reveal(container_release_step_pre); };
    assert(released.iommu_root_table == pre_u.iommu_root_table) by { reveal(kernel_thread_exit_fields); reveal(IommuRootTable::to_u); };
    assert(kernel_u_thread_exit_changed(pre_u, released, cpu_id, thrd_ptr, flushed_default_pcid)) by {
        kernel_thread_exit_fields_cpu_held_implies_u_cpu_array(pre, post, cpu_id, thrd_ptr, flushed_default_pcid);
        kernel_thread_exit_fields_and_unlocks_implies_u_container_map(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, flushed_default_pcid, true, false);
        kernel_thread_exit_fields_and_unlocks_implies_u_process_map(pre, post, cpu_id, prc_ptr, thrd_ptr, flushed_default_pcid, true);
        kernel_thread_exit_fields_and_unlocks_implies_u_thread_map(pre, post, cpu_id, thrd_ptr, flushed_default_pcid, true);
        kernel_thread_exit_fields_and_unlocks_implies_u_endpoint_map(pre, post, cpu_id, thrd_ptr, flushed_default_pcid, true);
        let zombie = old_u.prc_mp.spec_index(prc_ptr).owned_thrds.remove_value(thrd_ptr).len() == 0;
        let pcid = old_u.prc_mp.spec_index(prc_ptr).pcid;
        assert(released.ctn_mp == Map::new(pre_u.ctn_mp.dom(), |c: RwLockContainerPtr| {
            let container = pre_u.ctn_mp.spec_index(c);
            let quota_4k = if container.owned_pgs.contains(thrd_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k };
            if c == ctn_ptr {
                ContainerU {
                    zombie: container.zombie || (zombie && container.root_prc == prc_ptr), owned_thrds: container.owned_thrds.remove(thrd_ptr), quota_4k,
                    free_pcids: if zombie && process_sole_live_pcid_holder(old_u, prc_ptr) { container.free_pcids.push(pcid) } else { container.free_pcids }, ..container
                }
            } else { ContainerU { quota_4k, ..container } }
        })) by {
            assert_maps_equal!(released.ctn_mp, Map::new(pre_u.ctn_mp.dom(), |c: RwLockContainerPtr| {
                let container = pre_u.ctn_mp.spec_index(c);
                let quota_4k = if container.owned_pgs.contains(thrd_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k };
                if c == ctn_ptr {
                    ContainerU {
                        zombie: container.zombie || (zombie && container.root_prc == prc_ptr), owned_thrds: container.owned_thrds.remove(thrd_ptr), quota_4k,
                        free_pcids: if zombie && process_sole_live_pcid_holder(old_u, prc_ptr) { container.free_pcids.push(pcid) } else { container.free_pcids }, ..container
                    }
                } else { ContainerU { quota_4k, ..container } }
            }));
        };
        assert(pre_u.prc_mp.spec_index(prc_ptr) == (ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] })) by {
            vstd::map::lemma_map_insert_same(old_u.prc_mp, prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] });
        };
        assert(process_sole_live_pcid_holder(pre_u, prc_ptr) == process_sole_live_pcid_holder(old_u, prc_ptr)) by {
            if process_sole_live_pcid_holder(pre_u, prc_ptr) {
                assert_maps_equal!(old_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, old_u.prc_mp[prc_ptr]));
            }
        };
        reveal(kernel_thread_exit_fields); reveal(kernel_u_thread_exit_changed);
    };
}
} // verus!

// ---- container_lock_kill_container.rs ----
verus! {
impl KernelSteps {
    /// `end_kernel_step_container_released` with the premises of `end_kernel_step_restored_locks`: the section released cpu
    /// `cpu` and its container `ctn_ptr`, both write-held by the cpu since the previous step, and every lock/unlock cycle of
    /// the optional process and thread restored their payload and lock mode; every other map is as at the section's start.
    pub proof fn end_kernel_step_restored_locks_container_released(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu: CpuId, ctn_ptr: RwLockContainerPtr, process: Option<RwLockProcessPtr>,
        thread: Option<RwLockThreadPtr>,
    )
        requires
            krnl.inv(),
            old(self).snapshot_k().inv(),
            lctx.lock_phase() is Release,
            lctx.cpu_id() == cpu,
            typed_lock_maps_aligned(krnl, lctx),
            lctx.thread_lock_map().dom().is_empty(),
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            index_valid(NUM_CPUS, cpu),
            krnl.irt.view().owners() == old(self).snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == old(self).snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == old(self).snapshot_k().cpu_tlb.view(),
            krnl.pcid_needflush == old(self).snapshot_k().pcid_needflush,
            krnl.iommu_tlb.view() == old(self).snapshot_k().iommu_tlb.view(),
            krnl.cpu_op.view().view() == old(self).snapshot_k().cpu_op.view().view().update(cpu as int, cpu_op_after_step(old(self).snapshot_k().cpu_arr.spec_index(cpu).value.view().view().state)),
            old(self).snapshot_k().cpu_op.view().view()[cpu as int] is InStep,
            krnl.cpu_regs.view().view() =~= old(self).snapshot_k().cpu_regs.view().view(),
            krnl.cpu_trap_frame.view().view() =~= old(self).snapshot_k().cpu_trap_frame.view().view(),
            krnl.cpu_fp.view().view() =~= old(self).snapshot_k().cpu_fp.view().view(),
            krnl.dflt_pt == old(self).snapshot_k().dflt_pt,
            krnl.pci_bars == old(self).snapshot_k().pci_bars,
            krnl.cpu_arr.entries_unchanged_except(&old(self).snapshot_k().cpu_arr, cpu),
            krnl.cpu_arr.spec_index(cpu).view().view().view() == old(self).snapshot_k().cpu_arr.spec_index(cpu).view().view().view(),
            krnl.cpu_arr.spec_index(cpu).value.killer_info() == old(self).snapshot_k().cpu_arr.spec_index(cpu).value.killer_info(),
            old(self).snapshot_k().cpu_arr.spec_index(cpu).value.wlocked_by_thread(cpu),
            krnl.cpu_arr.spec_index(cpu).value.locking_thread() is None,
            krnl.it_mp == old(self).snapshot_k().it_mp,
            krnl.cpu_set_mp == old(self).snapshot_k().cpu_set_mp,
            krnl.sched_mp == old(self).snapshot_k().sched_mp,
            krnl.allc_4k_mp == old(self).snapshot_k().allc_4k_mp,
            krnl.allc_2m_mp == old(self).snapshot_k().allc_2m_mp,
            krnl.allc_1g_mp == old(self).snapshot_k().allc_1g_mp,
            krnl.cpu_offline_mp == old(self).snapshot_k().cpu_offline_mp,
            krnl.pcid_allc_mp == old(self).snapshot_k().pcid_allc_mp,
            krnl.ctn_mp.unchanged_except(&old(self).snapshot_k().ctn_mp, ctn_ptr),
            krnl.ctn_mp.spec_index(ctn_ptr).view() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_rodata() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_rodata(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_ghost() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_ghost(),
            krnl.ctn_mp.spec_index(ctn_ptr).being_killed() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).being_killed(),
            old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu),
            krnl.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
            ({
                let snap = old(self).snapshot_k();
                let c = snap.cpu_arr.spec_index(cpu).value.view().view();
                &&& c.owning_ctn == ctn_ptr
                &&& c.current_prc is Some
                &&& snap.prc_mp.dom().contains(c.current_prc->Some_0)
                &&& snap.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(snap.prc_mp.spec_index(c.current_prc->Some_0).view_rodata().view().depth))
            }),
            match process {
                Some(p) => {
                    &&& krnl.prc_mp.unchanged_except(&old(self).snapshot_k().prc_mp, p)
                    &&& krnl.prc_mp.spec_index(p).view() == old(self).snapshot_k().prc_mp.spec_index(p).view()
                    &&& krnl.prc_mp.spec_index(p).view_rodata() == old(self).snapshot_k().prc_mp.spec_index(p).view_rodata()
                    &&& krnl.prc_mp.spec_index(p).view_ghost() == old(self).snapshot_k().prc_mp.spec_index(p).view_ghost()
                    &&& krnl.prc_mp.spec_index(p).being_killed() == old(self).snapshot_k().prc_mp.spec_index(p).being_killed()
                    &&& krnl.prc_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().prc_mp.spec_index(p).lock_state_u()
                },
                None => krnl.prc_mp == old(self).snapshot_k().prc_mp,
            },
            match thread {
                Some(p) => {
                    &&& krnl.thrd_mp.unchanged_except(&old(self).snapshot_k().thrd_mp, p)
                    &&& krnl.thrd_mp.spec_index(p).view() == old(self).snapshot_k().thrd_mp.spec_index(p).view()
                    &&& krnl.thrd_mp.spec_index(p).being_killed() == old(self).snapshot_k().thrd_mp.spec_index(p).being_killed()
                    &&& krnl.thrd_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().thrd_mp.spec_index(p).lock_state_u()
                },
                None => krnl.thrd_mp == old(self).snapshot_k().thrd_mp,
            },
            krnl.edp_mp == old(self).snapshot_k().edp_mp,
            krnl.pt_mp == old(self).snapshot_k().pt_mp,
            krnl.pt_lower == old(self).snapshot_k().pt_lower,
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            container_release_step_pre(old(self).snapshot_u(), cpu),
            container_release_step(old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&self.snapshot_k(), krnl)) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
            reveal(kernel_process_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged);
            reveal(kernel_iommu_table_nonlock_fields_unchanged);
        };
        assert(kernel_endpoint_nonlock_fields_unchanged(self.snapshot_k().edp_mp, krnl.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&self.snapshot_k(), krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        self.end_kernel_step_container_released(krnl, lctx, cpu, ctn_ptr);
    }
}
} // verus!

// ---- container_lock_new_container.rs ----
verus! {
/// Releasing container `ctn_ptr` and changing nothing else projects to that container unlocked with no write owner.
pub proof fn kernel_container_write_released_implies_u_step(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        pre.ctn_mp.dom().contains(ctn_ptr),
        *post == (KernelK { ctn_mp: post.ctn_mp, ..*pre }),
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        post.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post) == (KernelU {
                ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }), ..old_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_container_lock_mode_changed_implies_u_container_map(pre, post, Some(ctn_ptr), LockStateU::Unlocked, None);
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    assert_seqs_equal!(kernel_k_to_kernel_u(*post).cpu_arr, kernel_k_to_kernel_u(*pre).cpu_arr, i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
    });
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, kernel_k_to_kernel_u(*pre).thrd_mp, t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
    });
}
} // verus!
