use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::kernel_step_spec::kernel_u_new_thread_changed;

/// K->U projection lemmas for lock-state, scheduling, process-table, container-publication, and peer-wakeup steps.
pub mod projection;
/// K->U point projections of single cpu, container, process, thread, endpoint, and page-table entries.
pub mod projection_at;
/// K->U projection lemmas for IPC dequeue, lock-mode changes, and the IPC block, call, accept, reply, and rendezvous steps.
pub mod projection_ipc;
/// K->U projection lemmas for process and thread publication, thread quota changes, and copied 4K mappings.
pub mod projection_publish;
/// K->U lemmas for quota, cpu, TLB, mapping, and lock-mode steps.
pub mod boundary;
/// Step-boundary wrappers of `KernelK` that record one section in `KernelSteps`, and the held lock ids and cpu running
/// states that the boundary's framing implies.
pub mod boundary_steps;
/// Step-boundary and end-step wrappers for exchanging one free 2M block with 512 free 4K pages of a thread's quota.
pub mod boundary_page_block_exchange;
/// K->U lemmas and the end-step recorder of the steps that write-lock the running process's container in a call's first
/// section and release it.
pub mod container_lock_step;
/// K->U lemmas of the hotplug child calls around its container lock step.
pub mod container_lock_hotplug;
/// K->U lemmas of new_endpoint around its container lock step.
pub mod container_lock_new_endpoint;
/// K->U lemmas of iommu_unmap_4k around its container lock step.
pub mod container_lock_iommu_unmap;
/// K->U lemmas of the root process thread_exit around its container lock step.
pub mod container_lock_thread_exit;
/// K->U lemmas of kill_container around its container lock step.
pub mod container_lock_kill_container;
/// K->U lemmas of new_container around its container lock step.
pub mod container_lock_new_container;
/// K->U lemmas for endpoint creation, thread exit, caller wakeup, and descriptor release steps.
pub mod boundary_endpoint_thread_exit;
/// `KernelSteps` recorders of the IPC block, call, accept, reply, and rendezvous steps.
pub mod end_kernel_step_ipc;
/// `KernelSteps` recorders of the quota, cpu offline/online, PCI attach, and cpu-off steps.
pub mod end_kernel_step_quota_cpu;
/// K->U lemmas for the steps that reclaim write-held killed threads or release the reclaiming cpu and thread, and the
/// lock-mode projections of held processes and containers.
pub mod killed_thread;
/// K->U lemmas for the steps of killing a process subtree.
pub mod kill;
/// K->U lemmas for the kill step that cuts a waiting victim from its caller.
pub mod kill_victim_caller_cut;
/// K->U lemmas for the steps that reclaim an empty process during a kill.
pub mod kill_reclaim;
/// K->U lemmas for the step that retires an empty zombie process during a kill.
pub mod kill_retire;
/// K->U lemmas for the steps of killing a container subtree.
pub mod kill_container;
/// K->U lemmas for the step that retires an empty marked container.
pub mod kill_container_retire;
/// K->U lemmas for the steps that move a marked container's free pages to the killer's container.
pub mod kill_container_pages;
/// K->U lemmas for the steps that move a marked container's cpus to the killer's container.
pub mod kill_container_cpus;
/// K->U lemmas for the steps that enter and walk a container kill.
pub mod kill_container_walk;
/// Generic K->U bindings of projected entries, the stored snapshot, and root-table detaches.
pub mod bindings;
/// K->U lemmas for the step that releases an endpoint with its last descriptor.
pub mod endpoint_release;
/// Per-map K->U lemmas of the IPC block and call-handoff, cpu-off, thread-quota, and lock-mode steps.
pub mod per_map_projection;
/// Per-map K->U lemmas of unchanged maps and of the steps that reclaim or retire a process during a kill.
pub mod kill_per_map_projection;
/// Per-map K->U lemmas of the cpu-and-page-owner step and the process-table lock-state-and-progress step.
pub mod owner_and_tables_per_map_projection;
/// Per-entry and domain K->U lemmas of the unwrapped user projection `kernel_k_to_kernel_u_unfolded`.
pub mod user_projection_at;
/// K->U lemmas of read-mode page-table steps: held-window mappings, read-mode entry and exit, and downgrade.
pub mod pagetable_read_mode;
pub mod new_process_read_mode;
/// Per-key and per-map K->U lemmas of the new-thread exit steps.
pub mod new_thread_finish_maps;
pub mod ipc_pages_tables;
/// K->U lemmas of IOMMU-table leaf publication and global IOTLB flush steps.
pub mod iommu_table_steps;
/// K->U lemmas of hardware TLB, IOTLB, and context-cache fills and of the TLB contents a CPU or the IOTLB may hold.
pub mod env_steps;
/// K->U lemma and step boundary of a section that read-locks or keeps read-holding one container's cpu set.
pub mod cpu_set_read_lock;
/// K->U lemmas and step boundary of a per-address TLB flush in a section that read-holds one container's cpu set.
pub mod cpu_tlb_va_flushed;
/// K->U lemma and step boundary of a section that returns 2M quota to one container.
pub mod container_quota_2m;
/// K->U lemmas and step boundaries of sections that return 1G quota to one container or move 1G quota to a process or thread.
pub mod container_quota_1g;
/// K->U lemma of a step that hides one user L4 entry of a page table.
pub mod table_hidden;
/// K->U lemmas and step boundary of a section that adds or clears one 2M leaf of a process's page table.
pub mod process_2m_mapping;
/// K->U lemmas and step boundary of sections that add, hide, or clear one 1G leaf or hide L3 entries of a write-held page table.
pub mod process_1g_mapping;
/// K->U lemma of a step that hides one resolving L3 entry of a page table.
pub mod pagetable_l3_hidden;
/// K facts that a container with its root process removed owns no process and a PCI-cleared process owns no PCI function.
pub mod killed_owner_sets_empty;
/// K->U lemma of a section that exchanges one thread's 4K and 2M quotas while changing only page, allocator, and lock state.
pub mod thread_quota_exchange;
/// K->U lemmas of sections that install or remove one IO 4K or 2M leaf together with its BAR mapping record.
pub mod pci_bar_mapping;
/// K->U lemmas that an owned 4K, 2M or 1G frame is named by no translation a cpu may use right now and by no IOTLB translation.
pub mod current_translation_frame;
/// K->U lemma of a section that changes one thread's lock mode, one page table's lock mode and window locks, and another thread's progress.
pub mod thread_pagetable_lock_modes;

pub use projection::*;
pub use projection_at::*;
pub use projection_ipc::*;
pub use projection_publish::*;
pub use boundary::*;
pub use boundary_steps::*;
pub use boundary_endpoint_thread_exit::*;
pub use container_lock_step::*;
pub use container_lock_hotplug::*;
pub use container_lock_new_endpoint::*;
pub use container_lock_iommu_unmap::*;
pub use container_lock_thread_exit::*;
pub use container_lock_kill_container::*;
pub use container_lock_new_container::*;
pub use killed_thread::*;
pub use kill::*;
pub use kill_victim_caller_cut::*;
pub use kill_reclaim::*;
pub use kill_retire::*;
pub use kill_container::*;
pub use kill_container_retire::*;
pub use kill_container_pages::*;
pub use kill_container_cpus::*;
pub use kill_container_walk::*;
pub use bindings::*;
pub use endpoint_release::*;
pub use per_map_projection::*;
pub use kill_per_map_projection::*;
pub use owner_and_tables_per_map_projection::*;
pub use user_projection_at::*;
pub use pagetable_read_mode::*;
pub use new_process_read_mode::*;
pub use new_thread_finish_maps::*;
pub use ipc_pages_tables::*;
pub use iommu_table_steps::*;
pub use env_steps::*;
pub use cpu_set_read_lock::*;
pub use cpu_tlb_va_flushed::*;
pub use container_quota_2m::*;
pub use container_quota_1g::*;
pub use table_hidden::*;
pub use process_2m_mapping::*;
pub use process_1g_mapping::*;
pub use pagetable_l3_hidden::*;
pub use killed_owner_sets_empty::*;
pub use thread_quota_exchange::*;
pub use pci_bar_mapping::*;
pub use current_translation_frame::*;
pub use thread_pagetable_lock_modes::*;

verus! {
/// The U steps recorded so far, with the K state at the last step boundary (`snapshot_k`) and its U state (`snapshot_u`). Each
/// boundary refreshes both snapshots after recording its own section; rebasing `snapshot_k` to a K state with the same U state
/// keeps `snapshot_u` and records no step.
pub tracked struct KernelSteps {
    ghost steps: Seq<KernelStep>,
    ghost snapshot_k: KernelK,
    ghost snapshot_u: KernelU,
}

impl KernelSteps {
    pub closed spec fn view(&self) -> Seq<KernelStep> { self.steps }
    pub closed spec fn snapshot_k(&self) -> KernelK { self.snapshot_k }
    pub closed spec fn snapshot_u(&self) -> KernelU { self.snapshot_u }

    #[verifier::type_invariant]
    pub open spec fn snapshots_consistent(&self) -> bool {
        self.snapshot_u() == kernel_k_to_kernel_u(self.snapshot_k())
    }

    pub proof fn new(krnl: &KernelK) -> (tracked ret: Self)
        ensures
            ret.view() == Seq::<KernelStep>::empty(),
            ret.snapshot_k() == *krnl,
            ret.snapshot_u() == kernel_k_to_kernel_u(*krnl),
    {
        KernelSteps { steps: Seq::empty(), snapshot_k: *krnl, snapshot_u: kernel_k_to_kernel_u(*krnl) }
    }

    /// Refresh K only if the complete projection still matches; otherwise retain
    /// the pending lock-mode transition for the next recording boundary.
    pub proof fn rebase_snapshot_k_if_unchanged(tracked &mut self, krnl: &KernelK)
        requires
            krnl.inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(self).snapshot_k(), krnl),
            kernel_endpoint_nonlock_fields_unchanged(old(self).snapshot_k().edp_mp, krnl.edp_mp),
            krnl.irt.view().owners() == old(self).snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == old(self).snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == old(self).snapshot_k().cpu_tlb.view(),
            krnl.iommu_tlb.view() == old(self).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(self).snapshot_k(), krnl),
        ensures
            final(self).view() == old(self).view(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).snapshot_u() == old(self).snapshot_u(),
            final(self).snapshot_u() == kernel_k_to_kernel_u(final(self).snapshot_k()),
            krnl.irt.view().owners() == final(self).snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == final(self).snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == final(self).snapshot_k().cpu_tlb.view(),
            krnl.iommu_tlb.view() == final(self).snapshot_k().iommu_tlb.view(),
            final(self).snapshot_k() == if old(self).snapshot_u() == kernel_k_to_kernel_u(*krnl) { *krnl } else { old(self).snapshot_k() },
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(self).snapshot_k(), krnl),
            kernel_endpoint_nonlock_fields_unchanged(final(self).snapshot_k().edp_mp, krnl.edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(self).snapshot_k(), krnl),
    {
        use_type_invariant(&*self);
        if self.snapshot_u() == kernel_k_to_kernel_u(*krnl) {
            *self = KernelSteps { steps: self.steps, snapshot_k: *krnl, snapshot_u: self.snapshot_u };
            kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*self, krnl);
        }
        assert(kernel_steps_prefix_unchanged(old(self).view(), self.view())) by { reveal(kernel_steps_prefix_unchanged); };
    }

    /// Strict stuttering boundary: the premises mention only K fields and lock modes.
    pub proof fn end_kernel_step_restored_locks(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu: CpuId,
        container: Option<RwLockContainerPtr>, process: Option<RwLockProcessPtr>, thread: Option<RwLockThreadPtr>,
        endpoint: Option<RwLockEndpointPtr>, table: Option<RwLockPageTableRoot>, allocator: Option<RwLockPcidAllocatorPtr>,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            krnl.irt.view().owners() == old(self).snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == old(self).snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == old(self).snapshot_k().cpu_tlb.view(),
            krnl.pcid_needflush == old(self).snapshot_k().pcid_needflush,
            krnl.iommu_tlb.view() == old(self).snapshot_k().iommu_tlb.view(),
            krnl.cpu_op.view().view() =~= old(self).snapshot_k().cpu_op.view().view(),
            krnl.cpu_regs.view().view() =~= old(self).snapshot_k().cpu_regs.view().view(),
            krnl.cpu_trap_frame.view().view() =~= old(self).snapshot_k().cpu_trap_frame.view().view(),
            krnl.cpu_fp.view().view() =~= old(self).snapshot_k().cpu_fp.view().view(),
            krnl.dflt_pt == old(self).snapshot_k().dflt_pt,
            krnl.pci_bars == old(self).snapshot_k().pci_bars,
            krnl.cpu_arr.entries_unchanged_except(&old(self).snapshot_k().cpu_arr, cpu),
            krnl.cpu_arr.spec_index(cpu).view().view().view() == old(self).snapshot_k().cpu_arr.spec_index(cpu).view().view().view(),
            krnl.cpu_arr.spec_index(cpu).value.killer_info() == old(self).snapshot_k().cpu_arr.spec_index(cpu).value.killer_info(),
            krnl.cpu_arr.spec_index(cpu).value.lock_state_u() == old(self).snapshot_k().cpu_arr.spec_index(cpu).value.lock_state_u(),
            krnl.it_mp == old(self).snapshot_k().it_mp,
            krnl.cpu_set_mp == old(self).snapshot_k().cpu_set_mp,
            krnl.sched_mp == old(self).snapshot_k().sched_mp,
            krnl.allc_4k_mp == old(self).snapshot_k().allc_4k_mp,
            krnl.allc_2m_mp == old(self).snapshot_k().allc_2m_mp,
            krnl.allc_1g_mp == old(self).snapshot_k().allc_1g_mp,
            krnl.cpu_offline_mp == old(self).snapshot_k().cpu_offline_mp,
            match allocator {
                Some(p) => {
                    &&& krnl.pcid_allc_mp.unchanged_except(&old(self).snapshot_k().pcid_allc_mp, p)
                    &&& krnl.pcid_allc_mp.spec_index(p).view() == old(self).snapshot_k().pcid_allc_mp.spec_index(p).view()
                    &&& krnl.pcid_allc_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().pcid_allc_mp.spec_index(p).lock_state_u()
                },
                None => krnl.pcid_allc_mp == old(self).snapshot_k().pcid_allc_mp,
            },
            match container {
                Some(p) => {
                    &&& krnl.ctn_mp.unchanged_except(&old(self).snapshot_k().ctn_mp, p)
                    &&& krnl.ctn_mp.spec_index(p).view() == old(self).snapshot_k().ctn_mp.spec_index(p).view()
                    &&& krnl.ctn_mp.spec_index(p).view_rodata() == old(self).snapshot_k().ctn_mp.spec_index(p).view_rodata()
                    &&& krnl.ctn_mp.spec_index(p).view_ghost() == old(self).snapshot_k().ctn_mp.spec_index(p).view_ghost()
                    &&& krnl.ctn_mp.spec_index(p).being_killed() == old(self).snapshot_k().ctn_mp.spec_index(p).being_killed()
                    &&& krnl.ctn_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().ctn_mp.spec_index(p).lock_state_u()
                    &&& krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u()
                },
                None => krnl.ctn_mp == old(self).snapshot_k().ctn_mp,
            },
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
            match endpoint {
                Some(p) => {
                    &&& krnl.edp_mp.unchanged_except(&old(self).snapshot_k().edp_mp, p)
                    &&& krnl.edp_mp.spec_index(p).view() == old(self).snapshot_k().edp_mp.spec_index(p).view()
                    &&& krnl.edp_mp.spec_index(p).being_killed() == old(self).snapshot_k().edp_mp.spec_index(p).being_killed()
                    &&& krnl.edp_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().edp_mp.spec_index(p).lock_state_u()
                },
                None => krnl.edp_mp == old(self).snapshot_k().edp_mp,
            },
            match table {
                Some(p) => {
                    &&& krnl.pt_mp.unchanged_except(&old(self).snapshot_k().pt_mp, p)
                    &&& krnl.pt_mp.spec_index(p).view().higher == old(self).snapshot_k().pt_mp.spec_index(p).view().higher
                    &&& krnl.pt_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().pt_mp.spec_index(p).lock_state_u()
                    &&& forall|q: RwLockPageTableRoot| #![trigger krnl.pt_lower.view().spec_index(q)] q != p ==> krnl.pt_lower.view().spec_index(q) == old(self).snapshot_k().pt_lower.view().spec_index(q)
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).mapping_4k() == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).mapping_4k()
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).mapping_2m() == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).mapping_2m()
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).mapping_1g() == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).mapping_1g()
                    &&& krnl.pt_mp.spec_index(p).view().higher.pci.mapping_counts() == old(self).snapshot_k().pt_mp.spec_index(p).view().higher.pci.mapping_counts()
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).lower.pt_window_locks
                },
                None => {
                    &&& krnl.pt_mp == old(self).snapshot_k().pt_mp
                    &&& krnl.pt_lower == old(self).snapshot_k().pt_lower
                },
            },
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == old(self).snapshot_u(),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_endpoint_nonlock_fields_unchanged(final(self).snapshot_k().edp_mp, krnl.edp_mp),
    {
        self.end_kernel_step_restored_locks_with_iommu_table(krnl, lctx, cpu, container, process, thread, endpoint, table, allocator, None);
    }

    /// `end_kernel_step_restored_locks` with one IOMMU table whose lock/unlock cycle restored its payload and lock mode.
    pub proof fn end_kernel_step_restored_locks_with_iommu_table(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu: CpuId,
        container: Option<RwLockContainerPtr>, process: Option<RwLockProcessPtr>, thread: Option<RwLockThreadPtr>,
        endpoint: Option<RwLockEndpointPtr>, table: Option<RwLockPageTableRoot>, allocator: Option<RwLockPcidAllocatorPtr>,
        iommu_table: Option<RwLockPageTableRoot>,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            krnl.irt.view().owners() == old(self).snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == old(self).snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == old(self).snapshot_k().cpu_tlb.view(),
            krnl.pcid_needflush == old(self).snapshot_k().pcid_needflush,
            krnl.iommu_tlb.view() == old(self).snapshot_k().iommu_tlb.view(),
            krnl.cpu_op.view().view() =~= old(self).snapshot_k().cpu_op.view().view(),
            krnl.cpu_regs.view().view() =~= old(self).snapshot_k().cpu_regs.view().view(),
            krnl.cpu_trap_frame.view().view() =~= old(self).snapshot_k().cpu_trap_frame.view().view(),
            krnl.cpu_fp.view().view() =~= old(self).snapshot_k().cpu_fp.view().view(),
            krnl.dflt_pt == old(self).snapshot_k().dflt_pt,
            krnl.pci_bars == old(self).snapshot_k().pci_bars,
            krnl.cpu_arr.entries_unchanged_except(&old(self).snapshot_k().cpu_arr, cpu),
            krnl.cpu_arr.spec_index(cpu).view().view().view() == old(self).snapshot_k().cpu_arr.spec_index(cpu).view().view().view(),
            krnl.cpu_arr.spec_index(cpu).value.killer_info() == old(self).snapshot_k().cpu_arr.spec_index(cpu).value.killer_info(),
            krnl.cpu_arr.spec_index(cpu).value.lock_state_u() == old(self).snapshot_k().cpu_arr.spec_index(cpu).value.lock_state_u(),
            match iommu_table {
                Some(p) => {
                    &&& krnl.it_mp.unchanged_except(&old(self).snapshot_k().it_mp, p)
                    &&& krnl.it_mp.spec_index(p).view() == old(self).snapshot_k().it_mp.spec_index(p).view()
                    &&& krnl.it_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().it_mp.spec_index(p).lock_state_u()
                },
                None => krnl.it_mp == old(self).snapshot_k().it_mp,
            },
            krnl.cpu_set_mp == old(self).snapshot_k().cpu_set_mp,
            krnl.sched_mp == old(self).snapshot_k().sched_mp,
            krnl.allc_4k_mp == old(self).snapshot_k().allc_4k_mp,
            krnl.allc_2m_mp == old(self).snapshot_k().allc_2m_mp,
            krnl.allc_1g_mp == old(self).snapshot_k().allc_1g_mp,
            krnl.cpu_offline_mp == old(self).snapshot_k().cpu_offline_mp,
            match allocator {
                Some(p) => {
                    &&& krnl.pcid_allc_mp.unchanged_except(&old(self).snapshot_k().pcid_allc_mp, p)
                    &&& krnl.pcid_allc_mp.spec_index(p).view() == old(self).snapshot_k().pcid_allc_mp.spec_index(p).view()
                    &&& krnl.pcid_allc_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().pcid_allc_mp.spec_index(p).lock_state_u()
                },
                None => krnl.pcid_allc_mp == old(self).snapshot_k().pcid_allc_mp,
            },
            match container {
                Some(p) => {
                    &&& krnl.ctn_mp.unchanged_except(&old(self).snapshot_k().ctn_mp, p)
                    &&& krnl.ctn_mp.spec_index(p).view() == old(self).snapshot_k().ctn_mp.spec_index(p).view()
                    &&& krnl.ctn_mp.spec_index(p).view_rodata() == old(self).snapshot_k().ctn_mp.spec_index(p).view_rodata()
                    &&& krnl.ctn_mp.spec_index(p).view_ghost() == old(self).snapshot_k().ctn_mp.spec_index(p).view_ghost()
                    &&& krnl.ctn_mp.spec_index(p).being_killed() == old(self).snapshot_k().ctn_mp.spec_index(p).being_killed()
                    &&& krnl.ctn_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().ctn_mp.spec_index(p).lock_state_u()
                    &&& krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u()
                },
                None => krnl.ctn_mp == old(self).snapshot_k().ctn_mp,
            },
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
            match endpoint {
                Some(p) => {
                    &&& krnl.edp_mp.unchanged_except(&old(self).snapshot_k().edp_mp, p)
                    &&& krnl.edp_mp.spec_index(p).view() == old(self).snapshot_k().edp_mp.spec_index(p).view()
                    &&& krnl.edp_mp.spec_index(p).being_killed() == old(self).snapshot_k().edp_mp.spec_index(p).being_killed()
                    &&& krnl.edp_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().edp_mp.spec_index(p).lock_state_u()
                },
                None => krnl.edp_mp == old(self).snapshot_k().edp_mp,
            },
            match table {
                Some(p) => {
                    &&& krnl.pt_mp.unchanged_except(&old(self).snapshot_k().pt_mp, p)
                    &&& krnl.pt_mp.spec_index(p).view().higher == old(self).snapshot_k().pt_mp.spec_index(p).view().higher
                    &&& krnl.pt_mp.spec_index(p).lock_state_u() == old(self).snapshot_k().pt_mp.spec_index(p).lock_state_u()
                    &&& forall|q: RwLockPageTableRoot| #![trigger krnl.pt_lower.view().spec_index(q)] q != p ==> krnl.pt_lower.view().spec_index(q) == old(self).snapshot_k().pt_lower.view().spec_index(q)
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).mapping_4k() == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).mapping_4k()
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).mapping_2m() == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).mapping_2m()
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).mapping_1g() == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).mapping_1g()
                    &&& krnl.pt_mp.spec_index(p).view().higher.pci.mapping_counts() == old(self).snapshot_k().pt_mp.spec_index(p).view().higher.pci.mapping_counts()
                    &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).lower.pt_window_locks
                },
                None => {
                    &&& krnl.pt_mp == old(self).snapshot_k().pt_mp
                    &&& krnl.pt_lower == old(self).snapshot_k().pt_lower
                },
            },
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == old(self).snapshot_u(),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_endpoint_nonlock_fields_unchanged(final(self).snapshot_k().edp_mp, krnl.edp_mp),
    {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&self.snapshot_k(), krnl)) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
            reveal(kernel_process_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
            reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
        };
        assert(kernel_endpoint_nonlock_fields_unchanged(self.snapshot_k().edp_mp, krnl.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&self.snapshot_k(), krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); reveal(container_pcid_allocator_wf); };
        self.end_kernel_step_unchanged(krnl, lctx);
    }

    pub proof fn end_kernel_step_unchanged(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(self).snapshot_k(), krnl),
            kernel_endpoint_nonlock_fields_unchanged(old(self).snapshot_k().edp_mp, krnl.edp_mp),
            krnl.irt.view().owners() == old(self).snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == old(self).snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == old(self).snapshot_k().cpu_tlb.view(),
            krnl.iommu_tlb.view() == old(self).snapshot_k().iommu_tlb.view(),
            krnl.cpu_op.view().view() =~= old(self).snapshot_k().cpu_op.view().view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(self).snapshot_k(), krnl),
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
            final(self).view() == old(self).view(),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == old(self).snapshot_u(),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_cpu_process_thread_nonlock_fields_unchanged(&final(self).snapshot_k(), krnl),
            kernel_endpoint_nonlock_fields_unchanged(final(self).snapshot_k().edp_mp, krnl.edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(&final(self).snapshot_k(), krnl),
    {
        use_type_invariant(&*self);
        assert(self.snapshot_u() == kernel_k_to_kernel_u(*krnl)) by { kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&self.snapshot_k(), krnl); };
        *self = KernelSteps { steps: self.steps, snapshot_k: *krnl, snapshot_u: self.snapshot_u };
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*self, krnl);
        assert(kernel_steps_prefix_unchanged(old(self).view(), self.view())) by { reveal(kernel_steps_prefix_unchanged); };
    }

    /// Finish without interleaving; append exactly the non-stuttering transition.
    proof fn end_kernel_step_raw(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
        ensures
            final(self).view() == record_u_change(old(self).view(), old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl)),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        *self = KernelSteps {
            steps: record_u_change(self.steps, self.snapshot_u, kernel_k_to_kernel_u(*krnl)),
            snapshot_k: *krnl, snapshot_u: kernel_k_to_kernel_u(*krnl),
        };
        reveal(kernel_steps_prefix_unchanged);
    }

    pub proof fn end_kernel_step_nonlock_fields_unchanged(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(self).snapshot_k(), krnl),
            kernel_endpoint_nonlock_fields_unchanged(old(self).snapshot_k().edp_mp, krnl.edp_mp),
            krnl.irt.view().owners() == old(self).snapshot_k().irt.view().owners(),
            krnl.irt.view().iommu_roots() == old(self).snapshot_k().irt.view().iommu_roots(),
            krnl.cpu_tlb.view() == old(self).snapshot_k().cpu_tlb.view(),
            krnl.iommu_tlb.view() == old(self).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(self).snapshot_k(), krnl),
        ensures
            forall|start: int| #![trigger final(self).view().subrange(start, old(self).view().len() as int)]
                0 <= start <= old(self).view().len() ==> final(self).view().subrange(start, old(self).view().len() as int) == old(self).view().subrange(start, old(self).view().len() as int),
            final(self).view() == record_u_change(old(self).view(), old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl)),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_new_thread(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, prc_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
        cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, uses_fp: bool, initial_endpoint: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_new_thread_fields(&old(self).snapshot_k(), krnl, prc_ptr, staging_thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, initial_endpoint, staging_progress),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        assert(self.snapshot_u() != kernel_k_to_kernel_u(*krnl)) by {
            reveal(kernel_new_thread_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&self.snapshot_k()); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Finish an endpoint creation: one quota of `staging_thrd_ptr` funds `new_edp_ptr`, installed at its
    /// descriptor `edp_idx`, with the staging thread's progress cleared.
    pub proof fn end_kernel_step_new_endpoint(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr,
        edp_idx: EndpointIdx, new_edp_ptr: RwLockEndpointPtr,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_new_endpoint_fields(&old(self).snapshot_k(), krnl, ctn_ptr, staging_thrd_ptr, edp_idx, new_edp_ptr, None),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        assert(self.snapshot_u() != kernel_k_to_kernel_u(*krnl)) by {
            reveal(kernel_new_endpoint_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&self.snapshot_k()); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Finish a thread exit: `thrd_ptr` leaves the kernel and `cpu_id` goes idle.
    pub proof fn end_kernel_step_thread_exit(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_thread_exit_fields(&old(self).snapshot_k(), krnl, cpu_id, thrd_ptr, flushed_default_pcid, false),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        assert(self.snapshot_u() != kernel_k_to_kernel_u(*krnl)) by {
            reveal(kernel_thread_exit_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&self.snapshot_k()); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_thread_state_changed(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, thrd_ptr: RwLockThreadPtr, old_state: ThreadState, new_state: ThreadState)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_thread_state_changed(&old(self).snapshot_k(), krnl, thrd_ptr),
            old(self).snapshot_k().thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            old(self).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().state == old_state,
            krnl.thrd_mp.spec_index(thrd_ptr).view().state == new_state,
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == record_u_change(old(self).view(), old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl)),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Finish a step in which the thread `thrd_ptr` left the thread map; append that step.
    pub proof fn end_kernel_step_thread_removed(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, thrd_ptr: RwLockThreadPtr)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            old(self).snapshot_k().thrd_mp.dom().contains(thrd_ptr),
            !krnl.thrd_mp.dom().contains(thrd_ptr),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&self.snapshot_k()); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_thread_syscall_progress_changed(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, thrd_ptr: RwLockThreadPtr)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            old(self).snapshot_k().thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            old(self).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() != krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
        ensures
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        assert(self.snapshot_u().thrd_mp.spec_index(thrd_ptr).syscall_progress != kernel_k_to_kernel_u(*krnl).thrd_mp.spec_index(thrd_ptr).syscall_progress) by {
            kernel_thread_projection_at(&self.snapshot_k(), thrd_ptr); kernel_thread_projection_at(krnl, thrd_ptr);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    /// Records the step of `set_pager`: the running thread `thrd_ptr` now names `pager_endpoint` as its pager endpoint, which
    /// changes the user view unless it named it already.
    pub proof fn thread_pager_endpoint_written_implies_user_view_change_recorded(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, thrd_ptr: RwLockThreadPtr, pager_endpoint: Option<EndpointIdx>)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            old(self).snapshot_k().thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).view().pager_edp_idx == pager_endpoint,
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == record_u_change(old(self).view(), old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl)),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
    {
        use_type_invariant(&*self);
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_context_switch(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, next_thread: RwLockThreadPtr, flushed_pcid: Option<Pcid>)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_context_switch_fields(&old(self).snapshot_k(), krnl, cpu_id, next_thread, flushed_pcid),
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)] old(self).snapshot_k().ctn_mp.dom().contains(p) ==> krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_u_context_switch_changed(kernel_k_to_kernel_u(old(self).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, next_thread, flushed_pcid),
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                let container = old_u.ctn_mp.spec_index(cpu.owning_ctn);
                let next = old_u.thrd_mp.spec_index(next_thread);
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& !(cpu.state is Off)
                &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
                &&& container.run_queues[cpu_id as int].len() > 0
                &&& container.run_queues[cpu_id as int][0] == next_thread
                &&& old_u.thrd_mp.dom().contains(next_thread)
                &&& next.lock_state is Unlocked
                &&& !next.being_killed
                &&& next.state is SCHEDULED
                &&& next.owning_ctn == cpu.owning_ctn
                &&& old_u.prc_mp.dom().contains(next.owning_prc)
                &&& cpu.current_thrd != Some(next_thread)
                &&& cpu.current_prc is Some == cpu.current_thrd is Some
                &&& (cpu.current_thrd is Some ==> {
                    let prev = old_u.thrd_mp.spec_index(cpu.current_thrd.unwrap());
                    &&& old_u.thrd_mp.dom().contains(cpu.current_thrd.unwrap())
                    &&& prev.lock_state is Unlocked
                    &&& !prev.being_killed
                    &&& prev.state == (ThreadState::RUNNING { cpu_id })
                    &&& prev.owning_prc == cpu.current_prc.unwrap()
                    &&& old_u.prc_mp.dom().contains(cpu.current_prc.unwrap())
                    &&& old_u.prc_mp.spec_index(cpu.current_prc.unwrap()).lock_state is Unlocked
                    &&& !old_u.prc_mp.spec_index(cpu.current_prc.unwrap()).being_killed
                })
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_context_switch_changed);
        use_type_invariant(&*self);
        assert({
            let pre_u = kernel_k_to_kernel_u(self.snapshot_k());
            let cpu = pre_u.cpu_arr[cpu_id as int];
            &&& cpu.lock_state is Unlocked
            &&& pre_u.thrd_mp.spec_index(next_thread).lock_state is Unlocked
            &&& cpu.current_thrd is Some ==> pre_u.thrd_mp.spec_index(cpu.current_thrd.unwrap()).lock_state is Unlocked
            &&& cpu.current_prc is Some ==> pre_u.prc_mp.spec_index(cpu.current_prc.unwrap()).lock_state is Unlocked
        }) by {
            reveal(kernel_context_switch_fields); kernel_cpu_projection_at(&self.snapshot_k(), cpu_id); kernel_thread_projection_at(&self.snapshot_k(), next_thread);
            if let Some(t) = self.snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().current_thrd { if self.snapshot_k().thrd_mp.dom().contains(t) { kernel_thread_projection_at(&self.snapshot_k(), t); } }
            if let Some(p) = self.snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().current_prc { if self.snapshot_k().prc_mp.dom().contains(p) { kernel_process_projection_at(&self.snapshot_k(), p); } }
        };
        assert(kernel_u_context_switch_changed(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, next_thread, flushed_pcid)) by {
            kernel_context_switch_fields_implies_u_step(&self.snapshot_k(), krnl, cpu_id, next_thread, flushed_pcid);
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_rebalance_pull(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, victim_cpu_id: CpuId, thread: RwLockThreadPtr)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_rebalance_pull_fields(&old(self).snapshot_k(), krnl, cpu_id, victim_cpu_id, thread),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_u_rebalance_pull_changed(kernel_k_to_kernel_u(old(self).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, victim_cpu_id, thread),
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                let queues = old_u.ctn_mp.spec_index(cpu.owning_ctn).run_queues;
                let t = old_u.thrd_mp.spec_index(thread);
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& index_valid(NUM_CPUS, victim_cpu_id)
                &&& victim_cpu_id != cpu_id
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Idle
                &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
                &&& queues[cpu_id as int].len() == 0
                &&& first_nonempty_shard(queues, 0, cpu_id) == Some(victim_cpu_id)
                &&& queues[victim_cpu_id as int].len() > 0
                &&& queues[victim_cpu_id as int][0] == thread
                &&& old_u.thrd_mp.dom().contains(thread)
                &&& t.lock_state is Unlocked
                &&& !t.being_killed
                &&& t.state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
                &&& t.owning_ctn == cpu.owning_ctn
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_rebalance_pull_changed);
        use_type_invariant(&*self);
        assert({
            let pre_u = kernel_k_to_kernel_u(self.snapshot_k());
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.thrd_mp.spec_index(thread).lock_state is Unlocked
        }) by {
            reveal(kernel_rebalance_pull_fields); kernel_cpu_projection_at(&self.snapshot_k(), cpu_id); kernel_thread_projection_at(&self.snapshot_k(), thread);
        };
        assert(kernel_u_rebalance_pull_changed(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, victim_cpu_id, thread)) by {
            kernel_rebalance_pull_fields_implies_u_step(&self.snapshot_k(), krnl, cpu_id, victim_cpu_id, thread);
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_rebalance_orphan_pull(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, victim_cpu_id: CpuId, thread: RwLockThreadPtr)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_rebalance_orphan_pull_fields(&old(self).snapshot_k(), krnl, cpu_id, victim_cpu_id, thread),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            final(self).snapshot_k() == *krnl,
            kernel_u_rebalance_orphan_pull_changed(kernel_k_to_kernel_u(old(self).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, victim_cpu_id, thread),
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                let queues = old_u.ctn_mp.spec_index(cpu.owning_ctn).run_queues;
                let t = old_u.thrd_mp.spec_index(thread);
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& index_valid(NUM_CPUS, victim_cpu_id)
                &&& victim_cpu_id != cpu_id
                &&& cpu.lock_state is Unlocked
                &&& !(cpu.state is Off)
                &&& old_u.ctn_mp.dom().contains(cpu.owning_ctn)
                &&& !cpu_serves_container(old_u, cpu.owning_ctn, victim_cpu_id)
                &&& queues[victim_cpu_id as int].len() > 0
                &&& queues[victim_cpu_id as int][0] == thread
                &&& old_u.thrd_mp.dom().contains(thread)
                &&& t.lock_state is Unlocked
                &&& !t.being_killed
                &&& t.state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
                &&& t.owning_ctn == cpu.owning_ctn
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_rebalance_orphan_pull_changed);
        use_type_invariant(&*self);
        assert({
            let pre_u = kernel_k_to_kernel_u(self.snapshot_k());
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.thrd_mp.spec_index(thread).lock_state is Unlocked
        }) by {
            reveal(kernel_rebalance_orphan_pull_fields); kernel_cpu_projection_at(&self.snapshot_k(), cpu_id); kernel_thread_projection_at(&self.snapshot_k(), thread);
        };
        assert(kernel_u_rebalance_orphan_pull_changed(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, victim_cpu_id, thread)) by {
            kernel_rebalance_orphan_pull_fields_implies_u_step(&self.snapshot_k(), krnl, cpu_id, victim_cpu_id, thread);
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }
}

/// An index below the length of a kept prefix keeps its recorded step.
pub proof fn kernel_steps_prefix_unchanged_index(before: Seq<KernelStep>, after: Seq<KernelStep>, i: int)
    requires
        kernel_steps_prefix_unchanged(before, after),
        0 <= i < before.len(),
    ensures
        after[i] == before[i],
{ reveal(kernel_steps_prefix_unchanged); }
}
