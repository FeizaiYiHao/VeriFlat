#[cfg(verus_keep_ghost)]
use cpu_tlb_management::cpu_array_wf;
use vstd::prelude::*;
use crate::*;
use vstd::simple_pptr::*;

verus! {
pub type PageTableLockedMap = LockedMap<RwLockPageTableRoot, PageTableBigLocked, (), (), PAGE_TABLE_HAS_KILL_STATE, PerCpuReaderSlots>;
pub type PageTableLowerMap = Map<RwLockPageTableRoot, PageTableLower>;
pub type IommuTableLockedMap = LockedMap<RwLockPageTableRoot, IommuTable, (), (), PAGE_TABLE_HAS_KILL_STATE>;
pub type PageLockedArray = LockedArray<Page, (), (), NUM_PAGES, NO_KILL_STATE, TokenCells<Page, (), (), NUM_PAGES, NO_KILL_STATE>>;
pub type CpuLockedArray = LockedArray<Cpu, (), Option<CpuId>, NUM_CPUS, CPU_HAS_KILL_STATE, TokenCells<Cpu, (), Option<CpuId>, NUM_CPUS, CPU_HAS_KILL_STATE>>;
pub type ContainerLockedMap = LockedMap<RwLockContainerPtr, Container, ReadOnlyNode<ContainerRO>, ContainerGhost, CONTAINER_HAS_KILL_STATE>;
pub type CpuSetLockedMap = LockedMap<RwLockCpuSetPtr, CpuSet, (), (), CPU_SET_HAS_KILL_STATE, PerCpuReaderSlots>;
pub type PcidAllocatorLockedMap = LockedMap<RwLockPcidAllocatorPtr, PcidAllocator, (), PcidAllocatorGhost, PCID_ALLOCATOR_HAS_KILL_STATE>;
pub type EndpointLockedMap = LockedMap<RwLockEndpointPtr, Endpoint, (), (), ENDPOINT_HAS_KILL_STATE>;
pub type PageAllocatorUnLockedMap<const SIZE: usize> = UnLockedMap<RwLockPageAllocatorPtr, PageAllocator<SIZE>>;
pub type ProcessLockedMap = LockedMap<RwLockProcessPtr, Process, ReadOnlyNode<ProcessRO>, ProcessGhost, PROCESS_HAS_KILL_STATE>;
pub type PageTableRwLock = LockCell<PageTableBigLocked, (), (), PAGE_TABLE_HAS_KILL_STATE, PerCpuReaderSlots>;
pub type IommuTableRwLock = LockCell<IommuTable, (), (), PAGE_TABLE_HAS_KILL_STATE>;
pub type CpuSetRwLock = LockCell<CpuSet, (), (), CPU_SET_HAS_KILL_STATE, PerCpuReaderSlots>;
pub type PcidAllocatorRwLock = LockCell<PcidAllocator, (), PcidAllocatorGhost, PCID_ALLOCATOR_HAS_KILL_STATE>;
pub type EndpointRwLock = LockCell<Endpoint, (), (), ENDPOINT_HAS_KILL_STATE>;
/// The kernel state: the lock maps and lock arrays of every kernel object, the root container, the default page table,
/// the PCI BAR table, and the ghost parts below.
/// `pt_lower` is the part of each page table of `pt_mp` under small (window) locks: its L2 pages, whose entries are the
/// 2M-window locks that each own the L1 page they link, the L1 pages, and the 4K and 2M leaves; `pt_mp` holds the L4
/// and L3 levels and the 1G leaves under the big lock.
/// `cpu_op` is each cpu's running state (`Off`, `Idle`, `User`, `Trap`, `InStep`); only the TCB primitives of
/// `cpu_op.rs` write it.
/// `cpu_regs` is the hardware register state of every cpu; the kernel never writes it, only the env events of user code and the
/// trap path do.
/// `cpu_trap_frame` holds, for each cpu that runs a thread, the sealed permission to that thread's trap frame.
/// `cpu_tlb` is the content of every cpu's TLB and paging-structure cache for each PCID; `iommu_tlb` is the IOTLB of
/// every IOMMU domain together with the context cache.
// `irt` leads the layout (`init.rs` pins its offset); `repr(C)` keeps that independent of lock-word niches.
#[repr(C)]
pub struct KernelK{
    pub irt: IommuRootTableLock,
    pub pt_mp: PageTableLockedMap,
    pub pt_lower: Tracked<PageTableLowerMap>,
    pub it_mp: IommuTableLockedMap,
    pub pg_arr: PageLockedArray,
    pub cpu_arr: CpuLockedArray,
    pub pcid_needflush: PcidNeedFlushArray,
    pub cpu_offline_mp: CpuOfflineFlagsUnLockedMap,
    pub pcid_counters_mp: PcidCountersUnLockedMap,
    pub cpu_hw_cr3_pcid: CpuHwCr3PcidArray,
    pub cpu_op: Tracked<CpuOpArray>,
    pub cpu_regs: Tracked<CpuRegsArray>,
    pub cpu_trap_frame: Tracked<CpuTrapFrameTable>,
    pub ctn_mp: ContainerLockedMap,
    pub sched_mp: SchedulerUnLockedMap,
    pub pcid_allc_mp: PcidAllocatorLockedMap,
    pub cpu_set_mp: CpuSetLockedMap,
    pub prc_mp: ProcessLockedMap,
    pub thrd_mp: ThreadLockedMap,
    pub edp_mp: EndpointLockedMap,
    pub allc_4k_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>,
    pub allc_2m_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_2M>,
    pub allc_1g_mp: PageAllocatorUnLockedMap<ALLOCATOR_SIZE_1G>,
    pub cpu_tlb: CpuTLB,
    pub iommu_tlb: IommuTLB,

    pub rt_ctn: RwLockContainerPtr, // Never dies

    pub dflt_pt: &'static ReadOnlyNode<PageTable>, // Read only, in its own static cell

    pub pci_bars: &'static PciBarTable, // Read only, in the boot glue's static cell
}

impl KernelK{
    /// Each subsystem is well formed on its own: the default page table, the page tables and their 2M windows, the IOMMU
    /// tables and root table, the page and cpu arrays, the TLBs, and the lock tokens of every object map.
    pub open spec fn subsystems_inv(&self) -> bool {
        // Default page table; page tables under the big lock and their 2M windows under small locks
        &&& self.default_pagetable_wf()
        &&& pagetable_objects_wf(self.pt_mp)
        &&& pagetable_lower_wf(self.pt_mp, self.pt_lower.view())
        &&& pagetable_window_holders_hold_pagetable(self.pt_mp, self.pt_lower.view())
        &&& pagetable_lower_backup_wf(self.pt_mp, self.pt_lower.view())
        &&& pagetable_hidden_leaves_only_when_locked(self.pt_mp, self.pt_lower.view())
        &&& pagetable_hidden_l1_only_when_locked(self.pt_mp, self.pt_lower.view())
        &&& pagetable_window_stale_cpus_only_when_locked(self.pt_mp, self.pt_lower.view())
        &&& pagetable_table_stale_cpus_only_when_wlocked(self.pt_mp)
        // IOMMU tables and the IOMMU root table
        &&& iommu_table_objects_wf(self.it_mp)
        &&& self.irt.inv()
        // Page array, cpu arrays, cpu running states, CPU TLB, and IOTLB
        &&& page_array_wf(self.pg_arr)
        &&& cpu_array_wf(self.cpu_arr, self.dflt_pt.view())
        &&& pcid_needflush_wf(self.pcid_needflush)
        &&& cpu_offline_flags_wf(self.cpu_offline_mp, self.cpu_arr)
        &&& cpu_hw_cr3_pcid_wf(self.cpu_hw_cr3_pcid, self.cpu_arr, self.pcid_needflush, self.cpu_op.view().view())
        // one cpu_op entry per cpu
        &&& self.cpu_op.view().view().len() == NUM_CPUS
        &&& self.cpu_regs.view().view().len() == NUM_CPUS
        &&& cpu_op_wf(self.cpu_op.view().view(), self.cpu_arr)
        &&& cpu_trap_frame_wf(self.cpu_trap_frame.view().view(), self.cpu_arr)
        &&& self.cpu_tlb.inv()
        &&& self.iommu_tlb.inv()
        // Lock tokens of the object maps and the allocators
        &&& container_objects_wf(self.ctn_mp)
        &&& process_objects_wf(self.prc_mp)
        &&& thread_objects_wf(self.thrd_mp)
        &&& scheduler_objects_wf(self.sched_mp)
        &&& cpu_set_objects_wf(self.cpu_set_mp)
        &&& pcid_counters_objects_wf(self.pcid_counters_mp)
        &&& pcid_allocator_objects_wf(self.pcid_allc_mp)
        &&& pcid_allocator_reservations_wf(self.pcid_allc_mp)
        &&& endpoint_objects_wf(self.edp_mp)
        &&& allocator_objects_wf(self.allc_4k_mp)
        &&& allocator_objects_wf(self.allc_2m_mp)
        &&& allocator_objects_wf(self.allc_1g_mp)
    }

    /// Pages, allocators, page tables, and IOMMU tables agree on each page's owner, state, and mappings.
    pub open spec fn memory_management_inv(&self) -> bool {
        // device BAR pages: the BAR table is well formed, its pages are never kernel-managed, and every IO leaf maps them
        &&& pci_bar_table_wf(self.pci_bars.view())
        &&& pci_bar_pages_unavailable_wf(self.pci_bars.view(), self.pg_arr)
        &&& pagetable_pci_mappings_wf(self.pci_bars.view(), self.pt_mp, self.pt_lower.view())
        // allocator pages, page owners, and huge pages
        &&& allocator_pages_wf(self.allc_4k_mp, self.allc_2m_mp, self.allc_1g_mp, self.pg_arr)
        &&& container_owned_pages_wf(self.ctn_mp, self.pg_arr)
        &&& hugepage_2m_wf(self.pg_arr)
        &&& hugepage_1g_wf(self.pg_arr)
        // a page's mappings agree with the page-table and IOMMU-table leaves
        &&& page_mappings_pagetable_wf(self.pt_mp, self.pt_lower.view(), self.pg_arr)
        &&& container_process_page_pagetable_wf(self.ctn_mp, self.prc_mp, self.pt_mp, self.pg_arr)
        &&& page_mappings_iommu_table_wf(self.ctn_mp, self.prc_mp, self.it_mp, self.pg_arr)
        // pages that hold kernel objects or table nodes agree with those objects
        &&& container_pages_wf(self.ctn_mp, self.pg_arr)
        &&& process_pages_wf(self.prc_mp, self.pg_arr)
        &&& pagetable_pages_wf(self.pt_mp, self.pt_lower.view(), self.pg_arr)
        &&& iommu_table_pages_wf(self.it_mp, self.pg_arr)
        &&& thread_pages_wf(self.thrd_mp, self.pg_arr)
        &&& scheduler_pages_wf(self.sched_mp, self.pg_arr)
        &&& cpu_set_pages_wf(self.cpu_set_mp, self.pg_arr)
        &&& pcid_allocator_pages_wf(self.pcid_allc_mp, self.pg_arr)
        &&& thread_staged_pages_wf(self.thrd_mp, self.pg_arr)
        &&& endpoint_pages_wf(self.edp_mp, self.pg_arr)
        // processes and their page tables and IOMMU tables name each other
        &&& process_pagetable_wf(self.prc_mp, self.pt_mp)
        &&& process_iommu_table_wf(self.prc_mp, self.it_mp)
        // emptied tables and hidden L4 and L3 entries
        &&& process_emptied_tables_wf(self.prc_mp, self.pt_mp, self.pt_lower.view(), self.it_mp, self.pg_arr)
        &&& pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(self.pt_mp, self.prc_mp)
        // owners of the pages that make up processes and kernel objects
        &&& process_object_pages_owner_wf(self.prc_mp, self.pt_mp, self.it_mp, self.pg_arr)
        &&& page_object_owner_wf(self.ctn_mp, self.thrd_mp, self.pg_arr)
        // allocators: free pages, containers, quotas, and retirement
        &&& allocator_free_page_ptrs_wf(self.allc_4k_mp)
        &&& allocator_free_page_ptrs_wf(self.allc_2m_mp)
        &&& allocator_free_page_ptrs_wf(self.allc_1g_mp)
        &&& container_allocator_quota_sum_wf(self.ctn_mp, self.prc_mp, self.thrd_mp, self.allc_4k_mp, self.allc_2m_mp, self.allc_1g_mp)
        &&& container_allocator_wf(self.ctn_mp, self.allc_4k_mp, self.allc_2m_mp, self.allc_1g_mp)
        &&& container_kill_retire_wf(self.ctn_mp, self.allc_4k_mp, self.allc_2m_mp, self.allc_1g_mp)
        &&& allocator_4k_free_lists_wf(self.allc_4k_mp, self.pg_arr)
        &&& allocator_2m_free_lists_wf(self.allc_2m_mp, self.pg_arr)
        &&& allocator_1g_free_lists_wf(self.allc_1g_mp, self.pg_arr)
        &&& allocator_1g_cpu_caches_empty_wf(self.allc_1g_mp)
    }

    /// Containers, processes, threads, endpoints, cpus, and schedulers point to each other consistently, and kill marks agree
    /// with the locks that hold them.
    pub open spec fn process_management_inv(&self) -> bool {
        &&& container_tree_wf(self.rt_ctn, self.ctn_mp)
        &&& container_process_wf(self.ctn_mp, self.prc_mp)
        &&& container_process_tree_wf(self.ctn_mp, self.prc_mp)
        // kill marks and process lock states
        &&& process_kill_mark_wf(self.ctn_mp, self.prc_mp)
        &&& container_kill_mark_wf(self.ctn_mp, self.prc_mp)
        &&& cpu_set_kill_mark_wf(self.ctn_mp, self.cpu_set_mp, self.prc_mp)
        &&& process_state_lock_wf(self.prc_mp)
        // each container's endpoints and cpus
        &&& container_endpoint_wf(self.ctn_mp, self.edp_mp)
        &&& container_cpu_wf(self.ctn_mp, self.cpu_set_mp, self.cpu_arr)
        // IPC: endpoint references and queues, callers and callees
        &&& thread_endpoint_descriptors_wf(self.thrd_mp, self.edp_mp)
        &&& thread_endpoint_queue_wf(self.thrd_mp, self.edp_mp)
        &&& thread_caller_callee_wf(self.thrd_mp)
        &&& container_thread_endpoint_wf(self.ctn_mp, self.thrd_mp, self.edp_mp)
        // schedulers, cpu sets, offline flags, PCID allocators, threads, and cpus of each container and process
        &&& container_scheduler_wf(self.ctn_mp, self.sched_mp)
        &&& container_cpu_set_wf(self.ctn_mp, self.cpu_set_mp)
        &&& container_cpu_offline_flags_wf(self.ctn_mp, self.cpu_offline_mp)
        &&& container_pcid_allocator_wf(self.ctn_mp, self.pcid_allc_mp)
        &&& pcid_allocator_pcid_counters_wf(self.pcid_allc_mp, self.pcid_counters_mp)
        &&& pcid_free_stack_wf(self.pcid_allc_mp, self.pcid_counters_mp)
        &&& process_pcid_counter_wf(self.ctn_mp, self.prc_mp, self.pcid_counters_mp)
        &&& thread_pcid_counter_reservation_wf(self.ctn_mp, self.thrd_mp, self.pcid_allc_mp, self.pcid_counters_mp)
        &&& thread_scheduler_wf(self.ctn_mp, self.thrd_mp, self.sched_mp)
        &&& container_thread_wf(self.ctn_mp, self.thrd_mp)
        &&& process_cpu_wf(self.prc_mp, self.cpu_arr)
        &&& process_thread_wf(self.prc_mp, self.thrd_mp)
        &&& process_emptied_threads_wf(self.prc_mp, self.thrd_mp)
        &&& thread_cpu_wf(self.thrd_mp, self.cpu_arr)
        // a zombie thread's killer: its container's for the root process, else its process's
        &&& thread_zombie_wf(self.ctn_mp, self.prc_mp, self.thrd_mp)
    }

    /// The kernel invariant: the three groups plus the IOMMU and TLB facts that span them, and the cached translations that
    /// pending user stores and DMA requests still use.
    pub open spec fn inv(&self) -> bool {
        &&& self.subsystems_inv()
        &&& self.memory_management_inv()
        &&& self.process_management_inv()
        // IOMMU root table, PCI function ownership, and IOTLB
        &&& process_iommu_root_table_wf(self.irt.view(), self.prc_mp, self.it_mp)
        &&& pci_function_ownership_wf(self.irt.view(), self.prc_mp, self.pt_mp)
        &&& iommu_tlb_wf(self.iommu_tlb, self.irt.view(), self.prc_mp, self.it_mp)
        &&& iommu_structure_cache_wf(self.iommu_tlb, self.irt.view(), self.it_mp)
        // Each cpu's dirty PCIDs, CPU TLBs, and paging-structure caches
        &&& cpu_dirty_map_wf(self.ctn_mp, self.cpu_set_mp, self.prc_mp, self.cpu_arr, self.cpu_tlb, self.pcid_needflush)
        &&& cpu_tlb_wf(self.cpu_tlb, self.pt_mp, self.pt_lower.view(), self.cpu_arr, self.pcid_needflush)
        &&& cpu_structure_cache_wf(self.cpu_tlb, self.pt_mp, self.pt_lower.view(), self.cpu_arr, self.pcid_needflush)
        // Pending user stores and DMA requests are still translated by a cached translation
        &&& store_buffers_empty_in_step_or_off(self.cpu_op.view())
        &&& pending_stores_covered_by_tlb(self.cpu_op.view(), self.cpu_hw_cr3_pcid, self.cpu_tlb)
        &&& pending_dma_covered_by_iotlb(self.iommu_tlb)
    }

    /// The default page table is well formed and empty, uses the kernel default PCID, and ends its kernel L4 entries at
    /// `KERNEL_MEM_END_L4INDEX`. Every page table of `pt_mp` has the same kernel L4 end.
    #[verifier::opaque]
    pub open spec fn default_pagetable_wf(&self) -> bool {
        &&& self.dflt_pt.view().inv()
        &&& self.dflt_pt.view().pcid_value() == KERNEL_DEFAULT_PCID
        &&& self.dflt_pt.view().is_empty()
        &&& self.dflt_pt.view().kernel_l4_end == KERNEL_MEM_END_L4INDEX
        &&& forall|pt: RwLockPageTableRoot|
            #![trigger self.pt_mp.spec_index(pt).view()]
            self.pt_mp.dom().contains(pt)
                ==>
                self.pt_mp.spec_index(pt).view().higher.kernel_l4_end == self.dflt_pt.view().kernel_l4_end
    }

    pub proof fn default_pagetable_wf_implies_view_inv(&self)
        requires self.default_pagetable_wf()
        ensures
            self.dflt_pt.view().inv(),
            page_ptr_valid(self.dflt_pt.view().cr3),
    { reveal(KernelK::default_pagetable_wf); self.dflt_pt.view().table_pages_wf_cr3_at(); }

    /// Page table `pt_ptr` shares the default table's kernel L4 range end, `KERNEL_MEM_END_L4INDEX`.
    pub proof fn default_pagetable_wf_at(&self, pt_ptr: RwLockPageTableRoot)
        requires
            self.default_pagetable_wf(),
            self.pt_mp.dom().contains(pt_ptr),
        ensures
            self.dflt_pt.view().kernel_l4_end == KERNEL_MEM_END_L4INDEX,
            self.pt_mp.spec_index(pt_ptr).view().higher.kernel_l4_end == self.dflt_pt.view().kernel_l4_end,
    { reveal(KernelK::default_pagetable_wf); }

    /// Trusted krnl-view step boundary.
    ///
    /// Models "end the current krnl-view atomic section and begin a
    /// new one." Between sections, the rest of the world may run
    /// arbitrary atomic sections. `kernel_step_boundary_framing` states what
    /// survives them:
    ///   - held-object preservation follows the lock interface: lock-protected payloads (`view`), immutable data,
    ///     protected lock state and tokens remain unchanged. Separate `view_ghost` metadata is lock-free writable
    ///     through its interface and may change, constrained by post-state invariants and typed lock alignment;
    ///     Erased metadata stored inside `view` is protected with that payload: a page table's `lower_backup` stays
    ///     fixed while its big lock is held and agrees with authoritative `pt_lower` while write-held.
    ///     A read-held page table or cpu set keeps this thread's read hold and reader token while other readers may
    ///     come and go;
    ///   - each held 2M window keeps its L2 entry, lock owner, linked L1 page,
    ///     and leaves; under a big Read hold, other windows may change while the payload backup stays stale;
    ///   - while the local cpu is inside a kernel step (this thread holds it),
    ///     its hardware cr3/pcid word stays unchanged; its running state stays
    ///     put or drops to Idle (a killer's running-to-idle IPI, a wake IPI);
    ///   - owners of held objects keep their read-only data: their pointers
    ///     cannot be freed and reused between sections;
    ///   - needflush entries are independent of the CPU lock: only entries
    ///     held in the typed needflush map are preserved;
    ///   - everything else may change arbitrarily, including map
    ///     domains (except for the fixed-size arrays `cpu_arr` and
    ///     `pg_arr`);
    ///   - the krnl invariant `inv()` is re-established by trust.
    /// Outside that framing, the LocalContext held-lock set is unchanged (we
    /// still hold what we held), and the krnl-view phase flips back to
    /// `Acquire`, ready for the next atomic section.
    ///
    /// Before interleaving, the boundary compares the completed krnl
    /// section's user projection with `steps.snapshot_u()`.  A changed
    /// projection is appended as one user step; an unchanged projection is
    /// an internal stuttering step and is omitted.  Only then may other
    /// threads interleave, after which the snapshot is refreshed.
    ///
    /// Preconditions:
    ///   - `inv()` holds (we entered the boundary in a wf state),
    ///   - `lock_phase is Release` (the current section
    ///     is done),
    ///   - `typed_lock_maps_aligned(self, lctx)` (physical locks and typed
    ///     entries agree),
    /// TCB maintenance rule: do not change this function's signature,
    /// contract, triggers, or body, or the body of `kernel_step_boundary_framing`,
    /// without the user's explicit approval.
    ///
    #[verifier::external_body]
    pub(super) proof fn kernel_step_boundary_raw(tracked &mut self, tracked lctx: &mut LocalContext, tracked steps: &mut KernelSteps)
        requires
            old(self).inv(),
            old(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            kernel_step_boundary_framing(*old(self), *final(self), *old(lctx)),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).lock_phase() is Acquire,
            // LocalContext is thread-local: the phase flips to Acquire,
            // while its identity and exact held-lock set stay put.
            final(lctx).thread_id() == old(lctx).thread_id(),
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k) ==> final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m) ==> final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g) ==> final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
            forall|major: LockMajorId| #![trigger old(lctx).held_lock_majors_lt(major)] old(lctx).held_lock_majors_lt(major) ==> final(lctx).held_lock_majors_lt(major),
            typed_lock_maps_aligned(final(self), final(lctx)),
            // Record this thread's completed section before refreshing the
            // snapshot to the post-interleaving projection.
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*old(self))),
            final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(self)),
            final(steps).snapshot_k() == *final(self),
    {
        unimplemented!()
    }
}

/// What the trusted step boundary `KernelK::kernel_step_boundary_raw` keeps from `pre` to `post` for the thread whose
/// local context across the boundary is `lctx`: the local cpu's hardware cr3/pcid word and its trap-frame slot while that cpu
/// is inside a kernel step, its running state unless an IPI drops it to Idle, the re-established invariant, every object
/// `lctx` holds, lock-id alignment, the default page table, and the read-only data of the owners of held objects.
/// Part of the boundary's TCB contract.
pub open spec fn kernel_step_boundary_framing(pre: KernelK, post: KernelK, lctx: LocalContext) -> bool {
    &&& index_valid(NUM_CPUS, lctx.cpu_id()) ==> {
        let local_cpu_id = lctx.cpu_id() as int;
        let pre_op = pre.cpu_op.view().view().spec_index(local_cpu_id);
        &&& pre_op is InStep ==> post.cpu_hw_cr3_pcid.spec_index(local_cpu_id).view() == pre.cpu_hw_cr3_pcid.spec_index(local_cpu_id).view()
        &&& post.cpu_op.view().view().spec_index(local_cpu_id) == pre_op || post.cpu_op.view().view().spec_index(local_cpu_id) is Idle
        &&& pre_op is InStep ==> {
            &&& post.cpu_trap_frame.view().view().dom().contains(lctx.cpu_id()) == pre.cpu_trap_frame.view().view().dom().contains(lctx.cpu_id())
            &&& pre.cpu_trap_frame.view().view().dom().contains(lctx.cpu_id()) ==> post.cpu_trap_frame.view().view().spec_index(lctx.cpu_id()) == pre.cpu_trap_frame.view().view().spec_index(lctx.cpu_id())
        }
    }
    &&& post.inv()
    &&& forall|cpu_id: CpuId, pcid: Pcid|
        #![trigger lctx.pcid_needflush_lock_map().dom().contains((cpu_id, pcid))]
        lctx.pcid_needflush_lock_map().dom().contains((cpu_id, pcid)) ==> {
            &&& post.pcid_needflush.spec_index(cpu_id, pcid).view_lock() == pre.pcid_needflush.spec_index(cpu_id, pcid).view_lock()
            &&& post.pcid_needflush.spec_index(cpu_id, pcid).is_init() == pre.pcid_needflush.spec_index(cpu_id, pcid).is_init()
            &&& post.pcid_needflush.spec_index(cpu_id, pcid).view() == pre.pcid_needflush.spec_index(cpu_id, pcid).view()
            &&& post.pcid_needflush.spec_index(cpu_id, pcid).view_rodata() == pre.pcid_needflush.spec_index(cpu_id, pcid).view_rodata()
            &&& post.pcid_needflush.spec_index(cpu_id, pcid).locking_thread() == pre.pcid_needflush.spec_index(cpu_id, pcid).locking_thread()
            &&& post.pcid_needflush.spec_index(cpu_id, pcid).control() == pre.pcid_needflush.spec_index(cpu_id, pcid).control()
        }
    // A held remote cpu that runs a thread may still trap, return to user mode, or divert to its idle loop once
    // marked; every other held cpu keeps its running state.
    &&& forall|cpu_id: CpuId|
        #![trigger lctx.cpu_lock_map().dom().contains(cpu_id)]
        lctx.cpu_lock_map().dom().contains(cpu_id) ==> {
            let op = post.cpu_op.view().view().spec_index(cpu_id as int);
            if cpu_id != lctx.cpu_id() && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running {
                op is User || op is Trap || (op is Idle && pre.cpu_arr.spec_index(cpu_id).view().being_killed())
            } else {
                op == pre.cpu_op.view().view().spec_index(cpu_id as int)
            }
        }
    &&& forall|c: RwLockContainerPtr|
        #![trigger lctx.container_lock_map().dom().contains(c)]
        lctx.container_lock_map().dom().contains(c) ==> {
            &&& post.ctn_mp.dom().contains(c)
            &&& post.ctn_mp.lock_id_by_key(c) == pre.ctn_mp.lock_id_by_key(c)
        }
    &&& forall|p: RwLockProcessPtr|
        #![trigger lctx.process_lock_map().dom().contains(p)]
        lctx.process_lock_map().dom().contains(p) ==> {
            &&& post.prc_mp.dom().contains(p)
            &&& post.prc_mp.lock_id_by_key(p) == pre.prc_mp.lock_id_by_key(p)
        }
    &&& forall|t: RwLockThreadPtr|
        #![trigger lctx.thread_lock_map().dom().contains(t)]
        lctx.thread_lock_map().dom().contains(t) ==> {
            &&& post.thrd_mp.dom().contains(t)
            &&& post.thrd_mp.lock_id_by_key(t) == pre.thrd_mp.lock_id_by_key(t)
        }
    &&& forall|pt: RwLockPageTableRoot|
        #![trigger lctx.pagetable_lock_map().dom().contains(pt)]
        lctx.pagetable_lock_map().dom().contains(pt) ==> {
            &&& post.pt_mp.dom().contains(pt)
            &&& post.pt_mp.lock_id_by_key(pt) == pre.pt_mp.lock_id_by_key(pt)
        }
    // Deliberately omitted: root-container equality across interleaving, and rodata of objects that are neither held
    // nor owners of held objects, whose pointers may be freed and reused. The default page table and the BAR table are read-only and are
    // framed directly. Final lock-id alignment remains explicit because it is a common next-section framing fact.
    &&& typed_lock_maps_aligned(&post, &lctx)
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& held_owner_rodata_unchanged(pre, post, lctx)
    // Held objects remain present; their relations preserve the protected state while allowing lock-free changes.
    &&& held_containers_unchanged(pre.ctn_mp, post.ctn_mp, &lctx)
    &&& held_processes_unchanged(pre.prc_mp, post.prc_mp, &lctx)
    &&& held_threads_unchanged(pre.thrd_mp, post.thrd_mp, &lctx)
    &&& held_endpoints_unchanged(pre.edp_mp, post.edp_mp, &lctx)
    &&& held_schedulers_unchanged(pre.sched_mp, post.sched_mp, &lctx)
    &&& held_pcid_allocators_unchanged(pre.pcid_allc_mp, post.pcid_allc_mp, &lctx)
    &&& held_cpu_sets_unchanged(pre.cpu_set_mp, post.cpu_set_mp, &lctx)
    &&& held_pagetables_unchanged(pre.pt_mp, post.pt_mp, &lctx)
    &&& held_pagetable_windows_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), &lctx)
    &&& held_iommu_tables_unchanged(pre.it_mp, post.it_mp, &lctx)
    &&& held_iommu_root_table_unchanged(pre.irt, post.irt, &lctx)
    &&& held_pages_unchanged(pre.pg_arr, post.pg_arr, &lctx)
    &&& held_cpus_unchanged(pre.cpu_arr, post.cpu_arr, &lctx)
    &&& held_allocator_objects_unchanged(pre.allc_4k_mp, post.allc_4k_mp, &lctx, PageSize::SZ4k)
    &&& held_allocator_objects_unchanged(pre.allc_2m_mp, post.allc_2m_mp, &lctx, PageSize::SZ2m)
    &&& held_allocator_objects_unchanged(pre.allc_1g_mp, post.allc_1g_mp, &lctx, PageSize::SZ1g)
    // A write holder's hidden leaves are never re-cached (`CAP.CM = 0`); the attached domains of its table may only gain present translations.
    &&& forall|it: RwLockPageTableRoot| #![trigger lctx.iommu_table_lock_map().dom().contains(it)]
        typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), it, TypedLockMode::Write) && iommu_table_tlb_entries_present(pre.iommu_tlb, pre.irt.view(), pre.it_mp, it)
            ==> iommu_table_tlb_entries_present(post.iommu_tlb, post.irt.view(), post.it_mp, it)
}

// ---- Held-lock / krnl-state alignment ----
// The LocalContext held-lock set and the krnl's physical lock state are exact mirrors. Each set entry carries both the
// current dynamic lock id and the object locator, so an id cannot be copied from one object to stand in for another.

/// Every lock this context holds orders below a locker whose held pages must stay under
/// `page_bound`: no needflush or cpu offline flag locks, no Off cpus, no scheduled threads, and no
/// allocator quota, cache, or pool locks.
pub open spec fn held_locks_order_below(k: &KernelK, lctx: &LocalContext, page_bound: LockMajorId) -> bool {
    &&& lctx.pcid_needflush_lock_map().dom().is_empty()
    &&& lctx.pcid_counter_lock_map().dom().is_empty()
    &&& lctx.pcid_allocator_lock_map().dom().is_empty()
    &&& lctx.cpu_offline_flag_lock_map().dom().is_empty()
    &&& forall|cpu_id: CpuId|
        #![trigger lctx.cpu_lock_map().dom().contains(cpu_id)]
        lctx.cpu_lock_map().dom().contains(cpu_id)
            ==>
            !(k.cpu_arr.spec_index(cpu_id).view().view().view().state is Off)
    &&& forall|p_i: PageIndex|
        #![trigger lctx.page_lock_map().dom().contains(p_i)]
        lctx.page_lock_map().dom().contains(p_i) ==> {
            let page = k.pg_arr.spec_index(p_i).view().view();
            if page_bound <= PAGETABLE_PAGE_MAJOR { page.orders_below_table_locks() } else { page.orders_below_allocator_locks() }
        }
    &&& forall|t: RwLockThreadPtr|
        #![trigger lctx.thread_lock_map().dom().contains(t)]
        lctx.thread_lock_map().dom().contains(t)
            ==>
            !(k.thrd_mp.spec_index(t).view().state is SCHEDULED)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ4k)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ2m)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ1g)
}

pub open spec fn typed_lock_maps_aligned(k: &KernelK, lctx: &LocalContext) -> bool {
    &&& k.pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id())
    &&& k.cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id())
    &&& (forall|cpu_id: CpuId|
        #![trigger typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write)]
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write)
        ==> k.cpu_arr.spec_index(cpu_id).view().view_ghost() == Some(lctx.cpu_id()))
    &&& k.pcid_needflush.typed_lock_map_aligned(lctx.pcid_needflush_lock_map(), lctx.thread_id())
    &&& (forall|cpu_id: CpuId, pcid: Pcid|
        #![trigger typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write)]
        typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write)
        ==> k.pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == Some(lctx.cpu_id()))
    &&& k.cpu_offline_mp.typed_flag_lock_map_aligned(lctx.cpu_offline_flag_lock_map(), lctx.thread_id())
    &&& iommu_root_table_typed_lock_map_aligned(k.irt, lctx.iommu_root_table_lock_map(), lctx.thread_id())
    &&& k.ctn_mp.typed_lock_map_aligned(lctx.container_lock_map(), lctx.thread_id())
    &&& k.prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id())
    &&& k.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id())
    &&& k.edp_mp.typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id())
    &&& k.sched_mp.typed_shard_lock_map_aligned(lctx.scheduler_lock_map(), lctx.thread_id())
    &&& k.pcid_counters_mp.typed_counter_lock_map_aligned(lctx.pcid_counter_lock_map(), lctx.thread_id())
    &&& k.pcid_allc_mp.typed_lock_map_aligned(lctx.pcid_allocator_lock_map(), lctx.thread_id())
    &&& k.cpu_set_mp.typed_lock_map_aligned(lctx.cpu_set_lock_map(), lctx.thread_id())
    &&& k.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id())
    &&& pagetable_window_typed_lock_map_aligned(k.pt_mp, k.pt_lower.view(), lctx.pagetable_window_lock_map(), lctx.pagetable_lock_map(), lctx.thread_id())
    &&& k.it_mp.typed_lock_map_aligned(lctx.iommu_table_lock_map(), lctx.thread_id())
    &&& k.allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id())
    &&& k.allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id())
    &&& k.allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id())
    &&& k.allc_2m_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_2m_lock_map(), lctx.thread_id())
    &&& k.allc_2m_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_2m_lock_map(), lctx.thread_id())
    &&& k.allc_2m_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_2m_lock_map(), lctx.thread_id())
    &&& k.allc_1g_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_1g_lock_map(), lctx.thread_id())
    &&& k.allc_1g_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_1g_lock_map(), lctx.thread_id())
    &&& k.allc_1g_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_1g_lock_map(), lctx.thread_id())
}

/// Locks a killer holds between steps: its running CPU, process and thread, the containers `containers`, plus the
/// objects it marked.
pub open spec fn killer_held_context(k: KernelK, lctx: LocalContext, killer_prc_ptr: RwLockProcessPtr, killer_thrd_ptr: RwLockThreadPtr, containers: Set<RwLockContainerPtr>) -> bool {
    &&& killer_held_context_except_tables(k, lctx, killer_prc_ptr, killer_thrd_ptr, containers)
    &&& lctx.page_lock_map().dom().is_empty()
    &&& lctx.pagetable_lock_map().dom().is_empty()
    &&& lctx.pagetable_window_lock_map().dom().is_empty()
    &&& lctx.iommu_table_lock_map().dom().is_empty()
}

/// `killer_held_context` without its empty page, page-table, and IOMMU-table lock maps.
pub open spec fn killer_held_context_except_tables(
    k: KernelK, lctx: LocalContext, killer_prc_ptr: RwLockProcessPtr, killer_thrd_ptr: RwLockThreadPtr, containers: Set<RwLockContainerPtr>,
) -> bool {
    let cpu_id = lctx.cpu_id();
    let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& lctx.cpu_lock_map().dom() =~= set![cpu_id]
    &&& typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write)
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(killer_prc_ptr)
    &&& cpu.current_thrd == Some(killer_thrd_ptr)
    &&& typed_lock_map_contains_mode(lctx.process_lock_map(), killer_prc_ptr, TypedLockMode::Write)
    &&& typed_lock_map_contains_mode(lctx.thread_lock_map(), killer_thrd_ptr, TypedLockMode::Write)
    &&& forall|p: RwLockProcessPtr|
        #![trigger lctx.process_lock_map().dom().contains(p)]
        lctx.process_lock_map().dom().contains(p)
            && p != killer_prc_ptr
            ==>
            k.prc_mp.spec_index(p).being_killed()
    &&& forall|t: RwLockThreadPtr|
        #![trigger lctx.thread_lock_map().dom().contains(t)]
        lctx.thread_lock_map().dom().contains(t)
            && t != killer_thrd_ptr
            ==>
            k.thrd_mp.spec_index(t).being_killed()
    &&& lctx.pcid_needflush_lock_map().dom().is_empty()
    &&& lctx.cpu_offline_flag_lock_map().dom().is_empty()
    &&& lctx.container_lock_map().dom() =~= containers
    &&& forall|c: RwLockContainerPtr|
        #![trigger lctx.container_lock_map().dom().contains(c)]
        lctx.container_lock_map().dom().contains(c)
            && c != cpu.owning_ctn
            ==>
            k.ctn_mp.spec_index(c).being_killed()
    &&& lctx.endpoint_lock_map().dom().is_empty()
    &&& lctx.scheduler_lock_map().dom().is_empty()
    &&& lctx.pcid_counter_lock_map().dom().is_empty()
    &&& lctx.pcid_allocator_lock_map().dom().is_empty()
    &&& forall|cpu_set_ptr: RwLockCpuSetPtr|
        #![trigger lctx.cpu_set_lock_map().dom().contains(cpu_set_ptr)]
        lctx.cpu_set_lock_map().dom().contains(cpu_set_ptr)
            ==>
            k.cpu_set_mp.spec_index(cpu_set_ptr).being_killed()
    &&& lctx.iommu_root_table_lock_map().dom().is_empty()
    &&& lctx.allocator_quota_4k_lock_map().dom().is_empty()
    &&& lctx.allocator_cache_4k_lock_map().dom().is_empty()
    &&& lctx.allocator_global_pool_4k_lock_map().dom().is_empty()
    &&& lctx.allocator_quota_2m_lock_map().dom().is_empty()
    &&& lctx.allocator_cache_2m_lock_map().dom().is_empty()
    &&& lctx.allocator_global_pool_2m_lock_map().dom().is_empty()
    &&& lctx.allocator_quota_1g_lock_map().dom().is_empty()
    &&& lctx.allocator_cache_1g_lock_map().dom().is_empty()
    &&& lctx.allocator_global_pool_1g_lock_map().dom().is_empty()
}

/// A killer holding only its own thread among threads and the containers `containers` may lock any thread of a
/// deeper container or of a deeper process of its container, whatever its state.
pub open spec fn killer_any_thread_lock_context(k: KernelK, lctx: LocalContext, thrd_ptr: RwLockThreadPtr, containers: Set<RwLockContainerPtr>) -> bool {
    let cpu = k.cpu_arr.spec_index(lctx.cpu_id()).view().view().view();
    let thread = k.thrd_mp.spec_index(thrd_ptr).view();
    &&& killer_held_context(k, lctx, cpu.current_prc->Some_0, cpu.current_thrd->Some_0, containers)
    &&& lctx.thread_lock_map().dom() =~= set![cpu.current_thrd->Some_0]
    &&& thread.ctn_depth > cpu.ctn_depth || (thread.ctn_depth == cpu.ctn_depth && thread.prc_depth > cpu.prc_depth)
}

/// Locks a thread holds while it reclaims killed threads: its running cpu, any containers and processes, its running
/// thread, and killed or marked threads, none of them waiting on an endpoint or a reply, in IPC transit, scheduled, or a zombie.
pub open spec fn killed_thread_reclaim_lock_context(k: KernelK, lctx: LocalContext) -> bool {
    let cpu_id = lctx.cpu_id();
    let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& lctx.cpu_lock_map().dom() =~= set![cpu_id]
    &&& cpu.state is Running
    &&& cpu.current_thrd is Some
    &&& lctx.thread_lock_map().dom().contains(cpu.current_thrd->Some_0)
    &&& forall|t: RwLockThreadPtr|
        #![trigger lctx.thread_lock_map().dom().contains(t)]
        lctx.thread_lock_map().dom().contains(t) ==> {
            let state = k.thrd_mp.spec_index(t).view().state;
            &&& t == cpu.current_thrd->Some_0 || state is KILLED || k.thrd_mp.spec_index(t).being_killed()
            &&& !(state.is_endpoint_waiting() || state.is_reply_waiting() || state is IPC_TRANSIT || state is SCHEDULED || state is ZOMBIE)
        }
    &&& lctx.page_lock_map().dom().is_empty()
    &&& lctx.pcid_needflush_lock_map().dom().is_empty()
    &&& lctx.cpu_offline_flag_lock_map().dom().is_empty()
    &&& lctx.endpoint_lock_map().dom().is_empty()
    &&& lctx.scheduler_lock_map().dom().is_empty()
    &&& lctx.pcid_counter_lock_map().dom().is_empty()
    &&& lctx.pcid_allocator_lock_map().dom().is_empty()
    &&& lctx.cpu_set_lock_map().dom().is_empty()
    &&& lctx.pagetable_lock_map().dom().is_empty()
    &&& lctx.iommu_table_lock_map().dom().is_empty()
    &&& lctx.iommu_root_table_lock_map().dom().is_empty()
    &&& lctx.holds_no_allocator_locks(PageSize::SZ4k)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ2m)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ1g)
}

/// The lock context of a killer that holds the waiting victim `thrd_ptr` of its kill while it drops the victim's descriptors: the
/// victim-free context, and the victim is the only held thread that waits for a reply.
pub open spec fn held_waiting_victim_lock_context(k: KernelK, lctx: LocalContext, thrd_ptr: RwLockThreadPtr) -> bool {
    &&& held_waiting_victim_free_lock_context(k, lctx)
    &&& forall|t: RwLockThreadPtr| #![trigger lctx.thread_lock_map().dom().contains(t)]
        lctx.thread_lock_map().dom().contains(t) && k.thrd_mp.spec_index(t).view().state is WAITING_REPLY ==> t == thrd_ptr
}

/// The lock context of a killer that holds a waiting victim of its kill, without naming the victim: its own cpu, its running thread,
/// marked or killed threads, and threads that wait for a reply; no page, endpoint, scheduler or allocator lock yet.
pub open spec fn held_waiting_victim_free_lock_context(k: KernelK, lctx: LocalContext) -> bool {
    let cpu_id = lctx.cpu_id();
    let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& lctx.cpu_lock_map().dom() =~= set![cpu_id]
    &&& cpu.state is Running
    &&& cpu.current_thrd is Some
    &&& lctx.thread_lock_map().dom().contains(cpu.current_thrd->Some_0)
    &&& forall|t: RwLockThreadPtr|
        #![trigger lctx.thread_lock_map().dom().contains(t)]
        lctx.thread_lock_map().dom().contains(t) ==> {
            let state = k.thrd_mp.spec_index(t).view().state;
            &&& t == cpu.current_thrd->Some_0 || state is KILLED || k.thrd_mp.spec_index(t).being_killed() || state is WAITING_REPLY
            &&& !(state.is_endpoint_waiting() || state is DANGLING || state is IPC_TRANSIT || state is SCHEDULED || state is ZOMBIE)
        }
    &&& lctx.page_lock_map().dom().is_empty()
    &&& lctx.pcid_needflush_lock_map().dom().is_empty()
    &&& lctx.cpu_offline_flag_lock_map().dom().is_empty()
    &&& lctx.endpoint_lock_map().dom().is_empty()
    &&& lctx.scheduler_lock_map().dom().is_empty()
    &&& lctx.pcid_counter_lock_map().dom().is_empty()
    &&& lctx.pcid_allocator_lock_map().dom().is_empty()
    &&& lctx.cpu_set_lock_map().dom().is_empty()
    &&& lctx.pagetable_lock_map().dom().is_empty()
    &&& lctx.iommu_table_lock_map().dom().is_empty()
    &&& lctx.iommu_root_table_lock_map().dom().is_empty()
    &&& lctx.holds_no_allocator_locks(PageSize::SZ4k)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ2m)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ1g)
}

/// Locks a thread holds while it frees the dead caller `dead_ptr` of a thread it holds: as while reclaiming killed threads, and also
/// the dead thread itself and, in the kill section, the waiting victim that is its callee.
pub open spec fn dead_caller_free_lock_context(k: KernelK, lctx: LocalContext, dead_ptr: RwLockThreadPtr) -> bool {
    let cpu_id = lctx.cpu_id();
    let cpu = k.cpu_arr.spec_index(cpu_id).view().view().view();
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& lctx.cpu_lock_map().dom() =~= set![cpu_id]
    &&& cpu.state is Running
    &&& cpu.current_thrd is Some
    &&& lctx.thread_lock_map().dom().contains(cpu.current_thrd->Some_0)
    &&& forall|t: RwLockThreadPtr|
        #![trigger lctx.thread_lock_map().dom().contains(t)]
        lctx.thread_lock_map().dom().contains(t) ==> {
            let state = k.thrd_mp.spec_index(t).view().state;
            &&& t == cpu.current_thrd->Some_0 || t == dead_ptr || state is KILLED || k.thrd_mp.spec_index(t).being_killed() || state is WAITING_REPLY
            &&& !(state.is_endpoint_waiting() || (state is DANGLING && t != dead_ptr) || state is IPC_TRANSIT || state is SCHEDULED || state is ZOMBIE)
        }
    &&& lctx.page_lock_map().dom().is_empty()
    &&& lctx.pcid_needflush_lock_map().dom().is_empty()
    &&& lctx.cpu_offline_flag_lock_map().dom().is_empty()
    &&& lctx.endpoint_lock_map().dom().is_empty()
    &&& lctx.scheduler_lock_map().dom().is_empty()
    &&& lctx.pcid_counter_lock_map().dom().is_empty()
    &&& lctx.pcid_allocator_lock_map().dom().is_empty()
    &&& lctx.cpu_set_lock_map().dom().is_empty()
    &&& lctx.pagetable_lock_map().dom().is_empty()
    &&& lctx.iommu_table_lock_map().dom().is_empty()
    &&& lctx.iommu_root_table_lock_map().dom().is_empty()
    &&& lctx.holds_no_allocator_locks(PageSize::SZ4k)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ2m)
    &&& lctx.holds_no_allocator_locks(PageSize::SZ1g)
}
}
