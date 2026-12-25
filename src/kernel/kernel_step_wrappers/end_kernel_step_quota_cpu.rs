use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::container_quota_1g::{
    kernel_process2thread_quota_1g_moved_implies_u_step, kernel_container2process_quota_1g_moved_implies_u_step,
    kernel_thread2process_quota_1g_moved_implies_u_step, kernel_process2container_quota_1g_moved_implies_u_step,
};
#[cfg(verus_keep_ghost)]
use super::boundary::{
    kernel_cpu_offline_request_changed_implies_u_step, kernel_cpu_online_changed_implies_u_step, kernel_cpu_went_off_fields_implies_u_step,
    kernel_process2thread_quota_2m_moved_implies_u_step, kernel_process2thread_quota_4k_moved_implies_u_step,
    kernel_container2process_quota_2m_moved_implies_u_step, kernel_container2process_quota_4k_moved_implies_u_step,
    kernel_thread2process_quota_2m_moved_implies_u_step, kernel_thread2process_quota_4k_moved_implies_u_step,
    kernel_process2container_quota_2m_moved_implies_u_step, kernel_process2container_quota_4k_moved_implies_u_step,
};

verus! {
impl KernelSteps {
    /// Ends the section in which the live process running on `cpu_id` took `delta` quota of page size `size` from its live container
    /// and released the cpu and the container, which the cpu write-held since the previous step.
    pub proof fn end_kernel_step_container2process_quota_moved(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int, size: PageSize)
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
            krnl.cpu_op.view().view() == old(self).snapshot_k().cpu_op.view().view().update(cpu_id as int,
                cpu_op_after_step(old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().state)),
            old(self).snapshot_k().cpu_op.view().view()[cpu_id as int] is InStep,
            krnl.cpu_arr.entries_unchanged_except(&old(self).snapshot_k().cpu_arr, cpu_id),
            kernel_cpu_nonlock_fields_unchanged(old(self).snapshot_k().cpu_arr, krnl.cpu_arr),
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
            krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            krnl.ctn_mp.unchanged_except(&old(self).snapshot_k().ctn_mp, ctn_ptr),
            krnl.ctn_mp.spec_index(ctn_ptr).view() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_rodata() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_rodata(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_ghost() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_ghost(),
            krnl.ctn_mp.spec_index(ctn_ptr).being_killed() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).being_killed(),
            old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
            krnl.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
            ({
                let snap = old(self).snapshot_k();
                let cpu = snap.cpu_arr.spec_index(cpu_id).value.view().view();
                &&& cpu.owning_ctn == ctn_ptr
                &&& cpu.current_prc is Some
                &&& snap.prc_mp.dom().contains(cpu.current_prc->Some_0)
                &&& snap.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(snap.prc_mp.spec_index(cpu.current_prc->Some_0).view_rodata().view().depth))
            }),
            kernel_container2process_quota_moved(&KernelK { cpu_arr: krnl.cpu_arr, cpu_op: krnl.cpu_op, ctn_mp: krnl.ctn_mp, ..old(self).snapshot_k() }, krnl, cpu_id, prc_ptr, ctn_ptr, delta, size),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            cpu_and_container_held(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
            cpu_thread_not_held(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
            kernel_u_container2process_quota_moved(cpu_and_container_unlocked(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
                kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, ctn_ptr, delta, size),
            {
                let old_u = cpu_and_container_unlocked(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id);
                let cpu = old_u.cpu_arr[cpu_id as int];
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Running
                &&& cpu.current_prc == Some(prc_ptr)
                &&& cpu.owning_ctn == ctn_ptr
                &&& old_u.ctn_mp.dom().contains(ctn_ptr)
                &&& old_u.ctn_mp.spec_index(ctn_ptr).lock_state is Unlocked
                &&& !old_u.ctn_mp.spec_index(ctn_ptr).being_killed
                &&& !old_u.ctn_mp.spec_index(ctn_ptr).zombie
                &&& container_u_quota(old_u.ctn_mp.spec_index(ctn_ptr), size) >= delta
                &&& old_u.prc_mp.dom().contains(prc_ptr)
                &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
                &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
                &&& process_u_quota(old_u.prc_mp.spec_index(prc_ptr), size) + delta <= usize::MAX
                &&& delta > 0
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_container2process_quota_moved); reveal(kernel_u_container2process_quota_4k_moved); reveal(kernel_u_container2process_quota_2m_moved); reveal(kernel_u_container2process_quota_1g_moved);
        use_type_invariant(&*self);
        let snap = self.snapshot_k();
        let mid = KernelK { cpu_arr: krnl.cpu_arr, cpu_op: krnl.cpu_op, ctn_mp: krnl.ctn_mp, ..snap };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &mid)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        kernel_cpu_and_container_released_implies_u_unlocked(&snap, &mid, cpu_id, ctn_ptr);
        assert({
            let pre_u = kernel_k_to_kernel_u(mid);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.ctn_mp.spec_index(ctn_ptr).lock_state is Unlocked
            &&& pre_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
        }) by {
            match size {
                PageSize::SZ4k => { reveal(kernel_container2process_quota_4k_moved); },
                PageSize::SZ2m => { reveal(kernel_container2process_quota_2m_moved); },
                PageSize::SZ1g => { reveal(kernel_container2process_quota_1g_moved); },
            }
            kernel_cpu_projection_at(&mid, cpu_id); kernel_container_projection_at(&mid, ctn_ptr); kernel_process_projection_at(&mid, prc_ptr);
        };
        assert(kernel_u_container2process_quota_moved(kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, ctn_ptr, delta, size)) by {
            match size {
                PageSize::SZ4k => { kernel_container2process_quota_4k_moved_implies_u_step(&mid, krnl, cpu_id, prc_ptr, ctn_ptr, delta); },
                PageSize::SZ2m => { kernel_container2process_quota_2m_moved_implies_u_step(&mid, krnl, cpu_id, prc_ptr, ctn_ptr, delta); },
                PageSize::SZ1g => { kernel_container2process_quota_1g_moved_implies_u_step(&mid, krnl, cpu_id, prc_ptr, ctn_ptr, delta); },
            }
            reveal(kernel_k_to_kernel_u);
        };
        kernel_cpu_projection_at(&snap, cpu_id); kernel_cpu_projection_at(krnl, cpu_id);
        assert(cpu_thread_not_held(kernel_k_to_kernel_u(snap), cpu_id)) by {
            lctx_no_thread_locks_implies_cpu_thread_not_wlocked(krnl, lctx); kernel_cpu_thread_not_wlocked_implies_u(krnl, cpu_id);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Ends the section in which the live process running on `cpu_id` gave `delta` quota of page size `size` back to its live
    /// container and released the cpu and the container, which the cpu write-held since the previous step.
    pub proof fn end_kernel_step_process2container_quota_moved(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int, size: PageSize)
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
            krnl.cpu_op.view().view() == old(self).snapshot_k().cpu_op.view().view().update(cpu_id as int,
                cpu_op_after_step(old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().state)),
            old(self).snapshot_k().cpu_op.view().view()[cpu_id as int] is InStep,
            krnl.cpu_arr.entries_unchanged_except(&old(self).snapshot_k().cpu_arr, cpu_id),
            kernel_cpu_nonlock_fields_unchanged(old(self).snapshot_k().cpu_arr, krnl.cpu_arr),
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
            krnl.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            krnl.ctn_mp.unchanged_except(&old(self).snapshot_k().ctn_mp, ctn_ptr),
            krnl.ctn_mp.spec_index(ctn_ptr).view() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_rodata() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_rodata(),
            krnl.ctn_mp.spec_index(ctn_ptr).view_ghost() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_ghost(),
            krnl.ctn_mp.spec_index(ctn_ptr).being_killed() == old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).being_killed(),
            old(self).snapshot_k().ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
            krnl.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
            ({
                let snap = old(self).snapshot_k();
                let cpu = snap.cpu_arr.spec_index(cpu_id).value.view().view();
                &&& cpu.owning_ctn == ctn_ptr
                &&& cpu.current_prc is Some
                &&& snap.prc_mp.dom().contains(cpu.current_prc->Some_0)
                &&& snap.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(snap.prc_mp.spec_index(cpu.current_prc->Some_0).view_rodata().view().depth))
            }),
            kernel_process2container_quota_moved(&KernelK { cpu_arr: krnl.cpu_arr, cpu_op: krnl.cpu_op, ctn_mp: krnl.ctn_mp, ..old(self).snapshot_k() }, krnl, cpu_id, prc_ptr, ctn_ptr, delta, size),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            cpu_and_container_held(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
            cpu_thread_not_held(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
            kernel_u_process2container_quota_moved(cpu_and_container_unlocked(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
                kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, ctn_ptr, delta, size),
            {
                let old_u = cpu_and_container_unlocked(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id);
                let cpu = old_u.cpu_arr[cpu_id as int];
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Running
                &&& cpu.current_prc == Some(prc_ptr)
                &&& cpu.owning_ctn == ctn_ptr
                &&& old_u.ctn_mp.dom().contains(ctn_ptr)
                &&& old_u.ctn_mp.spec_index(ctn_ptr).lock_state is Unlocked
                &&& !old_u.ctn_mp.spec_index(ctn_ptr).being_killed
                &&& !old_u.ctn_mp.spec_index(ctn_ptr).zombie
                &&& container_u_quota(old_u.ctn_mp.spec_index(ctn_ptr), size) + delta <= usize::MAX
                &&& old_u.prc_mp.dom().contains(prc_ptr)
                &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
                &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
                &&& process_u_quota(old_u.prc_mp.spec_index(prc_ptr), size) >= delta
                &&& delta > 0
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_process2container_quota_moved); reveal(kernel_u_process2container_quota_4k_moved); reveal(kernel_u_process2container_quota_2m_moved); reveal(kernel_u_process2container_quota_1g_moved);
        use_type_invariant(&*self);
        let snap = self.snapshot_k();
        let mid = KernelK { cpu_arr: krnl.cpu_arr, cpu_op: krnl.cpu_op, ctn_mp: krnl.ctn_mp, ..snap };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &mid)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        kernel_cpu_and_container_released_implies_u_unlocked(&snap, &mid, cpu_id, ctn_ptr);
        assert({
            let pre_u = kernel_k_to_kernel_u(mid);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.ctn_mp.spec_index(ctn_ptr).lock_state is Unlocked
            &&& pre_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
        }) by {
            match size {
                PageSize::SZ4k => { reveal(kernel_process2container_quota_4k_moved); },
                PageSize::SZ2m => { reveal(kernel_process2container_quota_2m_moved); },
                PageSize::SZ1g => { reveal(kernel_process2container_quota_1g_moved); },
            }
            kernel_cpu_projection_at(&mid, cpu_id); kernel_container_projection_at(&mid, ctn_ptr); kernel_process_projection_at(&mid, prc_ptr);
        };
        assert(kernel_u_process2container_quota_moved(kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, ctn_ptr, delta, size)) by {
            match size {
                PageSize::SZ4k => { kernel_process2container_quota_4k_moved_implies_u_step(&mid, krnl, cpu_id, prc_ptr, ctn_ptr, delta); },
                PageSize::SZ2m => { kernel_process2container_quota_2m_moved_implies_u_step(&mid, krnl, cpu_id, prc_ptr, ctn_ptr, delta); },
                PageSize::SZ1g => { kernel_process2container_quota_1g_moved_implies_u_step(&mid, krnl, cpu_id, prc_ptr, ctn_ptr, delta); },
            }
            reveal(kernel_k_to_kernel_u);
        };
        kernel_cpu_projection_at(&snap, cpu_id); kernel_cpu_projection_at(krnl, cpu_id);
        assert(cpu_thread_not_held(kernel_k_to_kernel_u(snap), cpu_id)) by {
            lctx_no_thread_locks_implies_cpu_thread_not_wlocked(krnl, lctx); kernel_cpu_thread_not_wlocked_implies_u(krnl, cpu_id);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Ends the section in which the live process running on `cpu_id` moved `delta` quota of page size `size` to its live running thread.
    pub proof fn end_kernel_step_process2thread_quota_moved(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int, size: PageSize)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_process2thread_quota_moved(&old(self).snapshot_k(), krnl, cpu_id, prc_ptr, thrd_ptr, delta, size),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_u_process2thread_quota_moved(kernel_k_to_kernel_u(old(self).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, thrd_ptr, delta, size),
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Running
                &&& cpu.current_prc == Some(prc_ptr)
                &&& cpu.current_thrd == Some(thrd_ptr)
                &&& old_u.prc_mp.dom().contains(prc_ptr)
                &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
                &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
                &&& process_u_quota(old_u.prc_mp.spec_index(prc_ptr), size) >= delta
                &&& old_u.thrd_mp.dom().contains(thrd_ptr)
                &&& old_u.thrd_mp.spec_index(thrd_ptr).lock_state is Unlocked
                &&& !old_u.thrd_mp.spec_index(thrd_ptr).being_killed
                &&& thread_u_quota(old_u.thrd_mp.spec_index(thrd_ptr), size) + delta <= usize::MAX
                &&& delta > 0
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_process2thread_quota_moved); reveal(kernel_u_process2thread_quota_4k_moved); reveal(kernel_u_process2thread_quota_2m_moved); reveal(kernel_u_process2thread_quota_1g_moved);
        use_type_invariant(&*self);
        let snap = self.snapshot_k();
        assert({
            let pre_u = kernel_k_to_kernel_u(snap);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).lock_state is Unlocked
        }) by {
            match size {
                PageSize::SZ4k => { reveal(kernel_process2thread_quota_4k_moved); },
                PageSize::SZ2m => { reveal(kernel_process2thread_quota_2m_moved); },
                PageSize::SZ1g => { reveal(kernel_process2thread_quota_1g_moved); },
            }
            kernel_cpu_projection_at(&snap, cpu_id); kernel_process_projection_at(&snap, prc_ptr); kernel_thread_projection_at(&snap, thrd_ptr);
        };
        assert(kernel_u_process2thread_quota_moved(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, thrd_ptr, delta, size)) by {
            match size {
                PageSize::SZ4k => { kernel_process2thread_quota_4k_moved_implies_u_step(&snap, krnl, cpu_id, prc_ptr, thrd_ptr, delta); },
                PageSize::SZ2m => { kernel_process2thread_quota_2m_moved_implies_u_step(&snap, krnl, cpu_id, prc_ptr, thrd_ptr, delta); },
                PageSize::SZ1g => { kernel_process2thread_quota_1g_moved_implies_u_step(&snap, krnl, cpu_id, prc_ptr, thrd_ptr, delta); },
            }
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Ends the section in which the live running thread on `cpu_id` gave `delta` quota of page size `size` back to its live process.
    pub proof fn end_kernel_step_thread2process_quota_moved(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int, size: PageSize)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_thread2process_quota_moved(&old(self).snapshot_k(), krnl, cpu_id, prc_ptr, thrd_ptr, delta, size),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_u_thread2process_quota_moved(kernel_k_to_kernel_u(old(self).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, thrd_ptr, delta, size),
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Running
                &&& cpu.current_prc == Some(prc_ptr)
                &&& cpu.current_thrd == Some(thrd_ptr)
                &&& old_u.prc_mp.dom().contains(prc_ptr)
                &&& old_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
                &&& !old_u.prc_mp.spec_index(prc_ptr).being_killed
                &&& process_u_quota(old_u.prc_mp.spec_index(prc_ptr), size) + delta <= usize::MAX
                &&& old_u.thrd_mp.dom().contains(thrd_ptr)
                &&& old_u.thrd_mp.spec_index(thrd_ptr).lock_state is Unlocked
                &&& !old_u.thrd_mp.spec_index(thrd_ptr).being_killed
                &&& thread_u_quota(old_u.thrd_mp.spec_index(thrd_ptr), size) >= delta
                &&& delta > 0
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_thread2process_quota_moved); reveal(kernel_u_thread2process_quota_4k_moved); reveal(kernel_u_thread2process_quota_2m_moved); reveal(kernel_u_thread2process_quota_1g_moved);
        use_type_invariant(&*self);
        let snap = self.snapshot_k();
        assert({
            let pre_u = kernel_k_to_kernel_u(snap);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.prc_mp.spec_index(prc_ptr).lock_state is Unlocked
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).lock_state is Unlocked
        }) by {
            match size {
                PageSize::SZ4k => { reveal(kernel_thread2process_quota_4k_moved); },
                PageSize::SZ2m => { reveal(kernel_thread2process_quota_2m_moved); },
                PageSize::SZ1g => { reveal(kernel_thread2process_quota_1g_moved); },
            }
            kernel_cpu_projection_at(&snap, cpu_id); kernel_process_projection_at(&snap, prc_ptr); kernel_thread_projection_at(&snap, thrd_ptr);
        };
        assert(kernel_u_thread2process_quota_moved(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, thrd_ptr, delta, size)) by {
            match size {
                PageSize::SZ4k => { kernel_thread2process_quota_4k_moved_implies_u_step(&snap, krnl, cpu_id, prc_ptr, thrd_ptr, delta); },
                PageSize::SZ2m => { kernel_thread2process_quota_2m_moved_implies_u_step(&snap, krnl, cpu_id, prc_ptr, thrd_ptr, delta); },
                PageSize::SZ1g => { kernel_thread2process_quota_1g_moved_implies_u_step(&snap, krnl, cpu_id, prc_ptr, thrd_ptr, delta); },
            }
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Records the offline-request step of `syscall_cpu_offline_request` or, with the cpu and the caller's container
    /// write-held since the previous step and released now (`held`), of `syscall_cpu_offline_request_child`.
    pub proof fn end_kernel_step_cpu_offline_request_changed(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
        target_cpu_id: CpuId, held: bool)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            held ==> lctx.cpu_id() == cpu_id && typed_lock_maps_aligned(krnl, lctx) && lctx.thread_lock_map().dom().is_empty(),
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_cpu_offline_request_changed(&old(self).snapshot_k(), krnl, cpu_id, ctn_ptr, target_cpu_id, held),
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)]
                old(self).snapshot_k().ctn_mp.dom().contains(p) && (!held || p != old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn)
                ==> krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            held ==> cpu_and_container_held(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
            held ==> cpu_thread_not_held(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
            ({
                let snap_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let old_u = if held { cpu_and_container_unlocked(snap_u, cpu_id) } else { snap_u };
                let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
                &&& kernel_u_cpu_offline_request_changed(old_u, kernel_k_to_kernel_u(*krnl), cpu_id, ctn_ptr, target_cpu_id)
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& old_u.cpu_arr[cpu_id as int].lock_state is Unlocked
                &&& old_u.cpu_arr[cpu_id as int].state is Running
                &&& old_u.ctn_mp.dom().contains(ctn_ptr)
                &&& old_u.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked
                &&& owner == old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn
                &&& owner != ctn_ptr ==> old_u.ctn_mp[owner].lock_state is Unlocked
                &&& owner != ctn_ptr ==> old_u.ctn_mp[ctn_ptr].parent == Some(owner) && old_u.ctn_mp.dom().contains(owner) && !old_u.ctn_mp[owner].being_killed && !old_u.ctn_mp[owner].zombie
                &&& index_valid(NUM_CPUS, target_cpu_id)
                &&& old_u.cpu_arr[target_cpu_id as int].owning_ctn == ctn_ptr
                &&& !(old_u.cpu_arr[target_cpu_id as int].state is Off)
                &&& !old_u.ctn_mp[ctn_ptr].cpu_offline_requests[target_cpu_id as int]
            }),
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_cpu_offline_request_changed);
        use_type_invariant(&*self);
        let snap = self.snapshot_k();
        let owner_k = snap.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn;
        assert({
            let snap_u = kernel_k_to_kernel_u(snap);
            let pre_u = if held { cpu_and_container_unlocked(snap_u, cpu_id) } else { snap_u };
            let owner = pre_u.cpu_arr[cpu_id as int].owning_ctn;
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked
            &&& owner == owner_k
            &&& owner != ctn_ptr ==> pre_u.ctn_mp[owner].lock_state is Unlocked
        }) by {
            reveal(kernel_cpu_offline_request_changed); kernel_cpu_projection_at(&snap, cpu_id);
            if snap.ctn_mp.dom().contains(ctn_ptr) { kernel_container_projection_at(&snap, ctn_ptr); }
            if snap.ctn_mp.dom().contains(owner_k) { kernel_container_projection_at(&snap, owner_k); }
            kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&snap);
        };
        assert(held ==> cpu_and_container_held(kernel_k_to_kernel_u(snap), cpu_id)) by {
            kernel_cpu_offline_request_changed_implies_u_step(&snap, krnl, cpu_id, ctn_ptr, target_cpu_id, held);
            reveal(kernel_k_to_kernel_u);
        };
        assert(kernel_u_cpu_offline_request_changed(if held { cpu_and_container_unlocked(self.snapshot_u(), cpu_id) } else { self.snapshot_u() },
            kernel_k_to_kernel_u(*krnl), cpu_id, ctn_ptr, target_cpu_id)) by {
            kernel_cpu_offline_request_changed_implies_u_step(&snap, krnl, cpu_id, ctn_ptr, target_cpu_id, held);
            reveal(kernel_k_to_kernel_u);
        };
        kernel_cpu_projection_at(&snap, cpu_id); kernel_cpu_projection_at(krnl, cpu_id);
        assert(held ==> cpu_thread_not_held(kernel_k_to_kernel_u(snap), cpu_id)) by {
            if held { lctx_no_thread_locks_implies_cpu_thread_not_wlocked(krnl, lctx); kernel_cpu_thread_not_wlocked_implies_u(krnl, cpu_id); }
        };
        self.end_kernel_step_raw(krnl, lctx);
    }
    /// Records the online step of `syscall_cpu_online` or, with the cpu and the caller's container write-held since the
    /// previous step and released now (`held`), of `syscall_cpu_online_child`.
    pub proof fn end_kernel_step_cpu_online_changed(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
        target_cpu_id: CpuId, held: bool)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            held ==> lctx.cpu_id() == cpu_id && typed_lock_maps_aligned(krnl, lctx) && lctx.thread_lock_map().dom().is_empty(),
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_cpu_online_changed(&old(self).snapshot_k(), krnl, cpu_id, ctn_ptr, target_cpu_id, held),
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)]
                old(self).snapshot_k().ctn_mp.dom().contains(p) && (!held || p != old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn)
                ==> krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            held ==> cpu_and_container_held(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
            held ==> cpu_thread_not_held(kernel_k_to_kernel_u(old(self).snapshot_k()), cpu_id),
            ({
                let snap_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let old_u = if held { cpu_and_container_unlocked(snap_u, cpu_id) } else { snap_u };
                let owner = old_u.cpu_arr[cpu_id as int].owning_ctn;
                &&& kernel_u_cpu_online_changed(old_u, kernel_k_to_kernel_u(*krnl), cpu_id, ctn_ptr, target_cpu_id)
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& old_u.cpu_arr[cpu_id as int].lock_state is Unlocked
                &&& old_u.cpu_arr[cpu_id as int].state is Running
                &&& old_u.cpu_arr[target_cpu_id as int].lock_state is Unlocked
                &&& old_u.ctn_mp.dom().contains(ctn_ptr)
                &&& old_u.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked
                &&& owner == old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn
                &&& owner != ctn_ptr ==> old_u.ctn_mp[owner].lock_state is Unlocked
                &&& owner != ctn_ptr ==> old_u.ctn_mp[ctn_ptr].parent == Some(owner) && old_u.ctn_mp.dom().contains(owner) && !old_u.ctn_mp[owner].being_killed && !old_u.ctn_mp[owner].zombie
                &&& index_valid(NUM_CPUS, target_cpu_id)
                &&& old_u.cpu_arr[target_cpu_id as int].owning_ctn == ctn_ptr
                &&& old_u.cpu_arr[target_cpu_id as int].state is Off
            }),
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_cpu_online_changed);
        use_type_invariant(&*self);
        let snap = self.snapshot_k();
        let owner_k = snap.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn;
        assert({
            let snap_u = kernel_k_to_kernel_u(snap);
            let pre_u = if held { cpu_and_container_unlocked(snap_u, cpu_id) } else { snap_u };
            let owner = pre_u.cpu_arr[cpu_id as int].owning_ctn;
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.cpu_arr[target_cpu_id as int].lock_state is Unlocked
            &&& pre_u.ctn_mp[ctn_ptr].cpu_set_lock is Unlocked
            &&& owner == owner_k
            &&& owner != ctn_ptr ==> pre_u.ctn_mp[owner].lock_state is Unlocked
        }) by {
            reveal(kernel_cpu_online_changed); kernel_cpu_projection_at(&snap, cpu_id); kernel_cpu_projection_at(&snap, target_cpu_id);
            if snap.ctn_mp.dom().contains(ctn_ptr) { kernel_container_projection_at(&snap, ctn_ptr); }
            if snap.ctn_mp.dom().contains(owner_k) { kernel_container_projection_at(&snap, owner_k); }
            kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&snap);
        };
        assert(held ==> cpu_and_container_held(kernel_k_to_kernel_u(snap), cpu_id)) by {
            kernel_cpu_online_changed_implies_u_step(&snap, krnl, cpu_id, ctn_ptr, target_cpu_id, held);
            reveal(kernel_k_to_kernel_u);
        };
        assert(kernel_u_cpu_online_changed(if held { cpu_and_container_unlocked(self.snapshot_u(), cpu_id) } else { self.snapshot_u() },
            kernel_k_to_kernel_u(*krnl), cpu_id, ctn_ptr, target_cpu_id)) by {
            kernel_cpu_online_changed_implies_u_step(&snap, krnl, cpu_id, ctn_ptr, target_cpu_id, held);
            reveal(kernel_k_to_kernel_u);
        };
        assert(held ==> cpu_thread_not_held(kernel_k_to_kernel_u(snap), cpu_id)) by {
            if held { lctx_no_thread_locks_implies_cpu_thread_not_wlocked(krnl, lctx); kernel_cpu_thread_not_wlocked_implies_u(krnl, cpu_id); }
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Records the attach step of `syscall_pci_attach_dma`: every lock is released again, only the context entry of
    /// `(bus, device, function)` now points at `root`, and the caller's IOMMU table without a DID adopts the
    /// function's candidate DID.
    pub proof fn end_kernel_step_pci_attach(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, bus: usize, device: usize, function: usize,
        root: PageTableRoot,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            index_valid(NUM_CPUS, cpu_id),
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().state is Running,
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().current_prc == Some(prc_ptr),
            old(self).snapshot_k().prc_mp.dom().contains(prc_ptr),
            old(self).snapshot_k().prc_mp.spec_index(prc_ptr).locking_thread() is None,
            !old(self).snapshot_k().prc_mp.spec_index(prc_ptr).being_killed(),
            !old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view().zombie,
            old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view().it_ptr is Some,
            old(self).snapshot_k().it_mp.spec_index(old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view().it_ptr->Some_0).locking_thread() is None,
            old(self).snapshot_k().pt_mp.dom().contains(old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view().pt_ptr),
            old(self).snapshot_k().pt_mp.spec_index(old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view().pt_ptr).view().higher.pci.view().dom().contains((bus, device, function)),
            pci_bdf_valid(bus, device, function),
            old(self).snapshot_k().irt.view().spec_index_iommu_root(bus, device, function) is None,
            kernel_pagetable_nonlock_fields_unchanged(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), krnl.pt_mp, krnl.pt_lower.view()),
            kernel_cpu_nonlock_fields_unchanged(old(self).snapshot_k().cpu_arr, krnl.cpu_arr),
            kernel_process_nonlock_fields_unchanged(old(self).snapshot_k().prc_mp, krnl.prc_mp),
            kernel_thread_nonlock_fields_unchanged(old(self).snapshot_k().thrd_mp, krnl.thrd_mp),
            krnl.dflt_pt == old(self).snapshot_k().dflt_pt,
            krnl.pci_bars == old(self).snapshot_k().pci_bars,
            krnl.it_mp.dom() == old(self).snapshot_k().it_mp.dom(),
            forall|p: RwLockPageTableRoot| #![trigger krnl.it_mp.spec_index(p)]
                old(self).snapshot_k().it_mp.dom().contains(p) ==> {
                    let table = old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view().it_ptr->Some_0;
                    let before = old(self).snapshot_k().it_mp.spec_index(p).view();
                    let after = krnl.it_mp.spec_index(p).view();
                    &&& after.did == if p != table { before.did } else if before.did is Some { before.did } else { Some(pci_bdf_flat_index(bus, device, function)) }
                    &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
                },
            kernel_endpoint_nonlock_fields_unchanged(old(self).snapshot_k().edp_mp, krnl.edp_mp),
            krnl.irt.view().owners() == old(self).snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == per_bdf_update(old(self).snapshot_k().irt.view().iommu_roots(), bus as int, device as int, function as int, Some(root)),
            krnl.cpu_tlb.view() == old(self).snapshot_k().cpu_tlb.view(),
            krnl.pcid_needflush == old(self).snapshot_k().pcid_needflush,
            krnl.iommu_tlb.view() == old(self).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(self).snapshot_k(), krnl),
            krnl.cpu_op.view().view() == old(self).snapshot_k().cpu_op.view().view(),
            krnl.cpu_regs.view().view() == old(self).snapshot_k().cpu_regs.view().view(),
            krnl.cpu_fp.view().view() == old(self).snapshot_k().cpu_fp.view().view(),
            krnl.cpu_trap_frame.view().view() == old(self).snapshot_k().cpu_trap_frame.view().view(),
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)]
                krnl.ctn_mp.dom().contains(p) && old(self).snapshot_k().ctn_mp.dom().contains(p) ==> {
                    &&& krnl.ctn_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().ctn_mp.spec_index(p).lock_state_u()
                    &&& krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u()
                },
            forall|p: RwLockProcessPtr| #![trigger krnl.prc_mp.spec_index(p)]
                krnl.prc_mp.dom().contains(p) && old(self).snapshot_k().prc_mp.dom().contains(p) ==> krnl.prc_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().prc_mp.spec_index(p).lock_state_u(),
            forall|p: RwLockPageTableRoot| #![trigger krnl.pt_mp.spec_index(p)]
                krnl.pt_mp.dom().contains(p) && old(self).snapshot_k().pt_mp.dom().contains(p) ==> {
                    &&& krnl.pt_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().pt_mp.spec_index(p).lock_state_u()
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).lower.pt_window_locks
                },
            forall|p: RwLockPageTableRoot| #![trigger krnl.it_mp.spec_index(p)]
                krnl.it_mp.dom().contains(p) && old(self).snapshot_k().it_mp.dom().contains(p) ==> krnl.it_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().it_mp.spec_index(p).lock_state_u(),
            forall|p: RwLockThreadPtr| #![trigger krnl.thrd_mp.spec_index(p)]
                krnl.thrd_mp.dom().contains(p) && old(self).snapshot_k().thrd_mp.dom().contains(p) ==> krnl.thrd_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().thrd_mp.spec_index(p).lock_state_u(),
            forall|p: RwLockEndpointPtr| #![trigger krnl.edp_mp.spec_index(p)]
                krnl.edp_mp.dom().contains(p) && old(self).snapshot_k().edp_mp.dom().contains(p) ==> krnl.edp_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().edp_mp.spec_index(p).lock_state_u(),
            forall|i: CpuId| #![trigger krnl.cpu_arr.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> krnl.cpu_arr.spec_index(i).value.lock_state_u() == old(self).snapshot_k().cpu_arr.spec_index(i).value.lock_state_u(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_u_pci_attach_dma_changed(kernel_k_to_kernel_u(old(self).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, bus, device, function),
            kernel_k_to_kernel_u(old(self).snapshot_k()).cpu_arr[cpu_id as int].lock_state is Unlocked,
            kernel_k_to_kernel_u(old(self).snapshot_k()).cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
            kernel_k_to_kernel_u(old(self).snapshot_k()).prc_mp[prc_ptr].lock_state is Unlocked,
            kernel_k_to_kernel_u(old(self).snapshot_k()).prc_mp[prc_ptr].it->Some_0.lock_state is Unlocked,
            ({
                let pre_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let process = pre_u.prc_mp[prc_ptr];
                &&& pre_u.cpu_arr[cpu_id as int].state is Running
                &&& pre_u.prc_mp.dom().contains(prc_ptr)
                &&& !process.being_killed
                &&& process.pt is Some
                &&& process.pt->Some_0.pci_functions.dom().contains((bus, device, function))
                &&& process.it is Some
                &&& !pre_u.iommu_root_table.attached[bus as int][device as int][function as int]
            }),
    {
        reveal(kernel_u_pci_attach_dma_changed);
        use_type_invariant(&*self);
        let snap = self.snapshot_k();
        let mid = KernelK { irt: krnl.irt, it_mp: krnl.it_mp, ..snap };
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, krnl)) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged); };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&mid, krnl);
        assert({
            let pre_u = kernel_k_to_kernel_u(snap);
            let attached = per_bdf_update(pre_u.iommu_root_table.attached, bus as int, device as int, function as int, true);
            let process = pre_u.prc_mp[prc_ptr];
            let table = process.it->Some_0;
            let did = match table.did { Some(did) => did, None => pci_bdf_flat_index(bus, device, function) };
            &&& kernel_k_to_kernel_u(mid) == (KernelU {
                prc_mp: pre_u.prc_mp.insert(prc_ptr, ProcessU { it: Some(PageTableU { did: Some(did), ..table }), ..process }),
                iommu_root_table: IommuRootTableU { attached, ..pre_u.iommu_root_table }, ..pre_u
            })
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.cpu_arr[cpu_id as int].state is Running
            &&& pre_u.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr)
            &&& pre_u.prc_mp.dom().contains(prc_ptr)
            &&& pre_u.prc_mp[prc_ptr].lock_state is Unlocked
            &&& !pre_u.prc_mp[prc_ptr].being_killed
            &&& pre_u.prc_mp[prc_ptr].pt is Some
            &&& pre_u.prc_mp[prc_ptr].pt->Some_0.pci_functions.dom().contains((bus, device, function))
            &&& pre_u.prc_mp[prc_ptr].it is Some
            &&& pre_u.prc_mp[prc_ptr].it->Some_0.lock_state is Unlocked
            &&& !pre_u.iommu_root_table.attached[bus as int][device as int][function as int]
        }) by {
            reveal(IommuRootTable::to_u); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&snap); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&mid);
            kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(&snap, &mid);
            kernel_cpu_projection_at(&snap, cpu_id); kernel_process_projection_at(&snap, prc_ptr);
            let pre_u = kernel_k_to_kernel_u(snap);
            let mid_u = kernel_k_to_kernel_u(mid);
            let attached = per_bdf_update(pre_u.iommu_root_table.attached, bus as int, device as int, function as int, true);
            assert_seqs_equal!(mid_u.iommu_root_table.attached == attached, b => {
                assert_seqs_equal!(mid_u.iommu_root_table.attached[b] == attached[b], d => {
                    assert_seqs_equal!(mid_u.iommu_root_table.attached[b][d] == attached[b][d], f => {});
                });
            });
            assert_seqs_equal!(mid_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(&snap, i as usize); kernel_cpu_projection_at(&mid, i as usize); } });
            assert_maps_equal!(mid_u.ctn_mp, pre_u.ctn_mp, c => { if snap.ctn_mp.dom().contains(c) { kernel_container_projection_at(&snap, c); kernel_container_projection_at(&mid, c); } });
            let process = pre_u.prc_mp[prc_ptr];
            let table = process.it->Some_0;
            let did = match table.did { Some(did) => did, None => pci_bdf_flat_index(bus, device, function) };
            reveal(kernel_process_nonlock_fields_unchanged); process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, prc_ptr);
            assert_maps_equal!(mid_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU { it: Some(PageTableU { did: Some(did), ..table }), ..process }), p => {
                if snap.prc_mp.dom().contains(p) { kernel_process_projection_at(&snap, p); kernel_process_projection_at(&mid, p); process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, p); }
            });
            assert_maps_equal!(mid_u.thrd_mp, pre_u.thrd_mp, t => { if snap.thrd_mp.dom().contains(t) { kernel_thread_projection_at(&snap, t); kernel_thread_projection_at(&mid, t); } });
            assert_maps_equal!(mid_u.edp_mp, pre_u.edp_mp, e => { if snap.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(&snap, e); kernel_endpoint_projection_at(&mid, e); } });
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Ends the section in which the live root process `prc_ptr` of a root container, running on `cpu_id`, claimed the unowned
    /// PCI function `(bus, device, function)` into the free entry `index` of its page table's PCI function array.
    pub proof fn end_kernel_step_pci_claim(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, bus: usize, device: usize, function: usize,
        index: int,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            index_valid(NUM_CPUS, cpu_id),
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().state is Running,
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().current_prc == Some(prc_ptr),
            old(self).snapshot_k().prc_mp.dom().contains(prc_ptr),
            old(self).snapshot_k().prc_mp.spec_index(prc_ptr).locking_thread() is None,
            !old(self).snapshot_k().prc_mp.spec_index(prc_ptr).being_killed(),
            !old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view().zombie,
            old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view_rodata().view().parent is None,
            old(self).snapshot_k().ctn_mp.dom().contains(old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn),
            old(self).snapshot_k().ctn_mp.spec_index(old(self).snapshot_k().prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn).view_rodata().view().parent is None,
            pci_bdf_valid(bus, device, function),
            old(self).snapshot_k().irt.view().spec_index_owner(bus, device, function) is None,
            0 <= index < PCI_FUNCTIONS_PER_PROCESS,
            ({
                let snap = old(self).snapshot_k();
                let root = snap.prc_mp.spec_index(prc_ptr).view().pt_ptr;
                let pci = snap.pt_mp.spec_index(root).view().higher.pci;
                &&& snap.pt_mp.dom().contains(root)
                &&& snap.pt_mp.spec_index(root).locking_thread() is None
                &&& krnl.pt_mp.spec_index(root).locking_thread() is None
                &&& pci.view().dom().len() < PCI_FUNCTIONS_PER_PROCESS
                &&& !pci.spec_entry(index).used
                &&& krnl.pt_mp.unchanged_except(&snap.pt_mp, root)
                &&& krnl.pt_mp.spec_index(root).view().higher == (PageTableHigher { pci: krnl.pt_mp.spec_index(root).view().higher.pci, ..snap.pt_mp.spec_index(root).view().higher })
                &&& krnl.pt_mp.spec_index(root).view().higher.pci.view() == pci.view().insert((bus, device, function), Set::<PciBarMapping>::empty())
            }),
            krnl.pt_lower == old(self).snapshot_k().pt_lower,
            kernel_cpu_nonlock_fields_unchanged(old(self).snapshot_k().cpu_arr, krnl.cpu_arr),
            kernel_process_nonlock_fields_unchanged(old(self).snapshot_k().prc_mp, krnl.prc_mp),
            kernel_thread_nonlock_fields_unchanged(old(self).snapshot_k().thrd_mp, krnl.thrd_mp),
            kernel_endpoint_nonlock_fields_unchanged(old(self).snapshot_k().edp_mp, krnl.edp_mp),
            kernel_iommu_table_nonlock_fields_unchanged(old(self).snapshot_k().it_mp, krnl.it_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(self).snapshot_k(), krnl),
            krnl.dflt_pt == old(self).snapshot_k().dflt_pt,
            krnl.pci_bars == old(self).snapshot_k().pci_bars,
            krnl.irt.view().iommu_roots() == old(self).snapshot_k().irt.view().iommu_roots(),
            krnl.irt.view().owners() == per_bdf_update(old(self).snapshot_k().irt.view().owners(), bus as int, device as int, function as int, Some(prc_ptr)),
            krnl.cpu_tlb.view() == old(self).snapshot_k().cpu_tlb.view(),
            krnl.pcid_needflush == old(self).snapshot_k().pcid_needflush,
            krnl.iommu_tlb.view() == old(self).snapshot_k().iommu_tlb.view(),
            krnl.cpu_op.view().view() == old(self).snapshot_k().cpu_op.view().view(),
            krnl.cpu_regs.view().view() == old(self).snapshot_k().cpu_regs.view().view(),
            krnl.cpu_fp.view().view() == old(self).snapshot_k().cpu_fp.view().view(),
            krnl.cpu_trap_frame.view().view() == old(self).snapshot_k().cpu_trap_frame.view().view(),
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)]
                krnl.ctn_mp.dom().contains(p) && old(self).snapshot_k().ctn_mp.dom().contains(p) ==> {
                    &&& krnl.ctn_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().ctn_mp.spec_index(p).lock_state_u()
                    &&& krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u()
                },
            forall|p: RwLockProcessPtr| #![trigger krnl.prc_mp.spec_index(p)]
                krnl.prc_mp.dom().contains(p) && old(self).snapshot_k().prc_mp.dom().contains(p) ==> krnl.prc_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().prc_mp.spec_index(p).lock_state_u(),
            forall|p: RwLockPageTableRoot| #![trigger krnl.pt_mp.spec_index(p)]
                krnl.pt_mp.dom().contains(p) && old(self).snapshot_k().pt_mp.dom().contains(p) ==> {
                    &&& krnl.pt_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().pt_mp.spec_index(p).lock_state_u()
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).lower.pt_window_locks
                },
            forall|p: RwLockPageTableRoot| #![trigger krnl.it_mp.spec_index(p)]
                krnl.it_mp.dom().contains(p) && old(self).snapshot_k().it_mp.dom().contains(p) ==> krnl.it_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().it_mp.spec_index(p).lock_state_u(),
            forall|p: RwLockThreadPtr| #![trigger krnl.thrd_mp.spec_index(p)]
                krnl.thrd_mp.dom().contains(p) && old(self).snapshot_k().thrd_mp.dom().contains(p) ==> krnl.thrd_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().thrd_mp.spec_index(p).lock_state_u(),
            forall|p: RwLockEndpointPtr| #![trigger krnl.edp_mp.spec_index(p)]
                krnl.edp_mp.dom().contains(p) && old(self).snapshot_k().edp_mp.dom().contains(p) ==> krnl.edp_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().edp_mp.spec_index(p).lock_state_u(),
            forall|i: CpuId| #![trigger krnl.cpu_arr.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> krnl.cpu_arr.spec_index(i).value.lock_state_u() == old(self).snapshot_k().cpu_arr.spec_index(i).value.lock_state_u(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_u_pci_claim_changed(kernel_k_to_kernel_u(old(self).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, bus, device, function),
            kernel_k_to_kernel_u(old(self).snapshot_k()).cpu_arr[cpu_id as int].lock_state is Unlocked,
            kernel_k_to_kernel_u(old(self).snapshot_k()).cpu_arr[cpu_id as int].current_prc == Some(prc_ptr),
            kernel_k_to_kernel_u(old(self).snapshot_k()).prc_mp[prc_ptr].lock_state is Unlocked,
            kernel_k_to_kernel_u(old(self).snapshot_k()).prc_mp[prc_ptr].pt->Some_0.lock_state is Unlocked,
            ({
                let pre_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let process = pre_u.prc_mp[prc_ptr];
                &&& pre_u.cpu_arr[cpu_id as int].state is Running
                &&& pre_u.prc_mp.dom().contains(prc_ptr)
                &&& !process.being_killed
                &&& process.parent is None
                &&& pre_u.ctn_mp.dom().contains(process.owning_ctn)
                &&& pre_u.ctn_mp[process.owning_ctn].parent is None
                &&& pre_u.iommu_root_table.owners[bus as int][device as int][function as int] is None
                &&& process.pt is Some
                &&& process.pt->Some_0.pci_functions.dom().len() < PCI_FUNCTIONS_PER_PROCESS
            }),
    {
        reveal(kernel_u_pci_claim_changed);
        use_type_invariant(&*self);
        let snap = self.snapshot_k();
        let root = snap.prc_mp.spec_index(prc_ptr).view().pt_ptr;
        let update = PciEntryUpdate::Claim { bus, device, function };
        let mid = KernelK { irt: snap.irt, pt_mp: snap.pt_mp, ..*krnl };
        reveal(kernel_process_nonlock_fields_unchanged);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
        assert(process_pagetable_wf(mid.prc_mp, mid.pt_mp)) by { reveal(process_pagetable_wf); };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &mid)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&snap, &mid)) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged);
        };
        kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&snap, &mid);
        kernel_pci_entry_updated_implies_u_step(&mid, krnl, root, index, update);
        assert({
            let pre_u = kernel_k_to_kernel_u(snap);
            let process = pre_u.prc_mp[prc_ptr];
            let table = process.pt->Some_0;
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.cpu_arr[cpu_id as int].state is Running
            &&& pre_u.cpu_arr[cpu_id as int].current_prc == Some(prc_ptr)
            &&& pre_u.prc_mp.dom().contains(prc_ptr)
            &&& process.lock_state is Unlocked
            &&& !process.being_killed
            &&& process.parent is None
            &&& pre_u.ctn_mp.dom().contains(process.owning_ctn)
            &&& pre_u.ctn_mp[process.owning_ctn].parent is None
            &&& pre_u.iommu_root_table.owners[bus as int][device as int][function as int] is None
            &&& process.pt is Some
            &&& table.lock_state is Unlocked
            &&& table.pci_functions.dom().len() < PCI_FUNCTIONS_PER_PROCESS
        }) by {
            kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&snap); snap.irt.view().to_u_eq_owners_and_attached();
            kernel_cpu_projection_at(&snap, cpu_id); kernel_process_projection_at(&snap, prc_ptr); kernel_process_projection_at(&mid, prc_ptr);
            kernel_container_projection_at(&snap, snap.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_cpu_went_off(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, flushed_default_pcid: bool)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_cpu_went_off_fields(&old(self).snapshot_k(), krnl, cpu_id, flushed_default_pcid),
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)] old(self).snapshot_k().ctn_mp.dom().contains(p) ==> krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u(),
            // The snapshot write-holds `cpu_id` for this section; the went-off step releases that hold.
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is Write,
            old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread()->Write_thrd_id == lctx.thread_id(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_u_cpu_went_off(kernel_k_to_kernel_u(old(self).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, flushed_default_pcid),
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is WriteLocked
                &&& !(cpu.state is Off)
                &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
                &&& old_u.ctn_mp[cpu.owning_ctn].cpu_set_lock is Unlocked
                &&& old_u.ctn_mp[cpu.owning_ctn].cpu_offline_requests[cpu_id as int]
                &&& cpu.current_prc is Some == cpu.current_thrd is Some
                &&& (cpu.current_thrd is Some ==> old_u.thrd_mp[cpu.current_thrd.unwrap()].lock_state is Unlocked && old_u.prc_mp[cpu.current_prc.unwrap()].lock_state is Unlocked)
                &&& (cpu.current_thrd is Some ==> {
                    let prev = old_u.thrd_mp[cpu.current_thrd->Some_0];
                    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd->Some_0)
                    &&& !prev.being_killed
                    &&& prev.state == (ThreadState::RUNNING { cpu_id })
                    &&& prev.owning_prc == cpu.current_prc->Some_0
                    &&& old_u.prc_mp.dom().contains(cpu.current_prc->Some_0)
                    &&& !old_u.prc_mp[cpu.current_prc->Some_0].being_killed
                })
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_cpu_went_off);
        use_type_invariant(&*self);
        assert({
            let pre_u = kernel_k_to_kernel_u(self.snapshot_k());
            let cpu = pre_u.cpu_arr[cpu_id as int];
            &&& cpu.lock_state is WriteLocked
            &&& pre_u.ctn_mp[cpu.owning_ctn].cpu_set_lock is Unlocked
            &&& (cpu.current_thrd is Some ==> pre_u.thrd_mp[cpu.current_thrd.unwrap()].lock_state is Unlocked && pre_u.prc_mp[cpu.current_prc.unwrap()].lock_state is Unlocked)
        }) by {
            reveal(kernel_cpu_went_off_fields); kernel_cpu_projection_at(&self.snapshot_k(), cpu_id);
            if self.snapshot_k().ctn_mp.dom().contains(self.snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn) { kernel_container_projection_at(&self.snapshot_k(), self.snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn); }
            if let Some(t) = self.snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().current_thrd { if self.snapshot_k().thrd_mp.dom().contains(t) { kernel_thread_projection_at(&self.snapshot_k(), t); } }
            if let Some(p) = self.snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().current_prc { if self.snapshot_k().prc_mp.dom().contains(p) { kernel_process_projection_at(&self.snapshot_k(), p); } }
        };
        assert(kernel_u_cpu_went_off(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, flushed_default_pcid)) by {
            kernel_cpu_went_off_fields_implies_u_step(&self.snapshot_k(), krnl, cpu_id, flushed_default_pcid);
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }
}
} // verus!
