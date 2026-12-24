use vstd::prelude::*;
use crate::*;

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
