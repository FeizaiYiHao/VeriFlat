use vstd::prelude::*;
use vstd::assert_seqs_equal;
use vstd::simple_pptr::*;
verus! {
use crate::*;

/// Deepest page-table level installed so far for the 4K page being mapped.
pub ghost enum Map4kDirectory { None, L4, L3, L2 }

/// Page-table lock mode of a 4K mapping: big lock read, small locks filling, or small locks after filling.
pub ghost enum Map4kPhase { Read, Fill, Filled }

/// Deepest page-table level installed so far for the 2M page being mapped; a 2M leaf needs no L1 page.
pub ghost enum Map2mDirectory { None, L4, L3 }

/// Page-table lock mode of a 2M mapping: big lock read, small locks filling, or small locks after filling.
pub ghost enum Map2mPhase { Read, Fill, Filled }

/// Page-table lock state of a pages rendezvous: unlocked, big lock read, small locks filling, or small locks after filling.
pub ghost enum IpcPagesPhase { Unlocked, Read, Fill, Filled }

/// Process creation: the shared `range`, the child's initial registers, whether its first thread uses floating point, and its
/// endpoint, whether it gets an IOMMU table, the child's PCID, fixed by the enter step (popped from the container's free PCIDs, or
/// the calling process's own for the shared-PCID call), and the child once it is published.
pub ghost struct NewProcessProgress {
    pub range: VaRange4k, pub regs: Registers, pub uses_fp: bool, pub edp_idx: Option<EndpointIdx>, pub with_iommu: bool, pub pcid: Pcid,
    pub child: Option<RwLockProcessPtr>,
}

/// Container creation: the shared `range`, the quotas, the donated cpu, the root process's initial
/// registers, whether its root thread uses floating point, the caller's descriptor whose endpoint seeds the root thread, and the
/// child container once it is published.
pub ghost struct NewContainerProgress {
    pub range: VaRange4k, pub funding: usize, pub prc_quota: usize, pub transfer_cpu_id: CpuId, pub regs: Registers, pub uses_fp: bool,
    pub edp_idx: Option<EndpointIdx>, pub child_ctn: Option<RwLockContainerPtr>,
}

/// The syscall a share belongs to, with the objects and arguments its later steps need.
pub ghost enum Share4kOrigin {
    NewProcess(NewProcessProgress),
    NewContainer(NewContainerProgress),
    IpcPages { peer: RwLockThreadPtr },
    /// `syscall_share_caller_4k`: from the running thread's process into the process of its recorded caller; the recorded
    /// caller's quota pays for the directory pages.
    ShareCaller4k,
}

/// Where a kill stands at the marked process it works on.
pub ghost enum KillStage {
    /// No thread of the process is marked: the kill descends into a child, marks a thread, or reclaims the process.
    Walk,
    /// The process's first thread `thrd_ptr` is marked and write-held until it leaves the process.
    Thread { thrd_ptr: RwLockThreadPtr },
    /// The process's page table and IOMMU table are write-locked while its leaves are reclaimed; `flushed` records that
    /// the released translations are gone from every cpu.
    Reclaim { flushed: bool },
    /// The process's quota of size `returned` and of every smaller size went back to its container.
    Quota { returned: PageSize },
    /// The process's tables are empty and unlocked.
    TablesEmptied,
    /// The process is a zombie whose table structure is being retired.
    Retire,
}

/// Where a container kill stands at the marked container it works on.
pub ghost enum ContainerKillStage {
    /// The kill descends into a child container, marks the container's root process, or moves on to its cpus.
    Walk,
    /// The kill works on the marked process `prc_ptr` of the container at `stage`.
    Process { prc_ptr: RwLockProcessPtr, stage: KillStage },
    /// The container owns neither children nor processes: its cpus move to the killer's container.
    Cpus,
    /// No cpu belongs to the container: its free pages move to the killer's container.
    Pages,
    /// The container has no free page left and is being retired.
    Retire,
}

/// Progress of a multi-step syscall owned by the write-locked thread.
#[allow(inconsistent_fields)]
pub ghost enum SyscallProgress {
    Mmap4k { range: VaRange4k, mapped: usize, directory: Map4kDirectory, phase: Map4kPhase },
    Unmap4k { range: VaRange4k, unmapped: usize, flushed: bool },
    /// Unmapping of the 4K pages of `range` in the process of the running thread's recorded caller; the first `unmapped` leaves are
    /// cleared, and `flushed` records the TLB flush.
    UnmapCaller4k { range: VaRange4k, unmapped: usize, flushed: bool },
    /// Anonymous 2M mapping of `range`; the first `mapped` pages are done, `directory` is the level installed for the next one, and
    /// `flushed` records that the hidden empty L1 tables of the range were flushed from every cpu, so reclaiming them may proceed.
    Mmap2m { range: VaRange2m, mapped: usize, directory: Map2mDirectory, phase: Map2mPhase, flushed: bool },
    /// Unmapping of the 2M pages of `range`; the first `unmapped` leaves are hidden, and `flushed` records the TLB flush.
    Unmap2m { range: VaRange2m, unmapped: usize, flushed: bool },
    /// Anonymous 1G mapping of `range` under the page table's write lock; the first `mapped` pages are done, `directory` records that
    /// the L3 page for the next one is installed, `hidden` that the range's L3 entries linking an L2 page were hidden, and `flushed`
    /// that they were flushed from every cpu, so reclaiming their L2 and L1 pages may proceed.
    Mmap1g { range: VaRange1g, mapped: usize, directory: bool, hidden: bool, flushed: bool },
    /// Unmapping of the 1G pages of `range` under the page table's write lock; the first `unmapped` leaves are hidden, and `flushed` records the TLB flush.
    Unmap1g { range: VaRange1g, unmapped: usize, flushed: bool },
    /// Mapping of one BAR page of a PCI function owned by the caller's process at `va`; `directory` is the level installed for it.
    MapPciBar4k { va: VAddr, directory: Map4kDirectory },
    /// Mapping of one 2M BAR page of a PCI function owned by the caller's process at `va`; `directory` is the level installed for
    /// it, and `flushed` records that the hidden empty L1 table under `va` was flushed from every cpu, so reclaiming it may proceed.
    MapPciBar2m { va: VAddr, directory: Map2mDirectory, flushed: bool },
    /// Unmapping of the BAR page mapped at `va`; `flushed` records the TLB flush.
    UnmapPciBar4k { va: VAddr, flushed: bool },
    /// Unmapping of the 2M BAR page mapped at `va`; `flushed` records the TLB flush.
    UnmapPciBar2m { va: VAddr, flushed: bool },
    /// IOMMU mapping of the caller's pages at `va_range` into its IOMMU table at `iova_range`; the first `mapped` pages are done.
    IommuMap4k { va_range: VaRange4k, iova_range: VaRange4k, mapped: usize, directory: Map4kDirectory },
    /// IOMMU unmapping of `iova_range`; the first `unmapped` pages are done, and `flushed` records the IOTLB flush.
    IommuUnmap4k { iova_range: VaRange4k, unmapped: usize, flushed: bool },
    /// Process creation before its range is shared into the child.
    NewProcess(NewProcessProgress),
    /// Container creation before its range is shared into the child container's root process.
    NewContainer(NewContainerProgress),
    /// Sharing the first `shared` pages of `source_range` into `target_range` for `origin`; `directory` is the
    /// target-table directory level installed for the next page.
    Share4k { source_range: VaRange4k, target_range: VaRange4k, shared: usize, directory: Map4kDirectory, origin: Share4kOrigin },
    /// A pages rendezvous with `peer` before its checks, with both page tables locked as `phase`, or
    /// after its page tables are released with the recorded result.
    IpcPages { source_range: VaRange4k, target_range: VaRange4k, peer: RwLockThreadPtr, phase: IpcPagesPhase, result: Option<RetValueType> },
    /// An endpoint rendezvous whose `peer` is in transit; the caller sends when `caller_sends`, and its
    /// own payload names descriptor `payload_edp_idx`.
    IpcEndpoint { peer: RwLockThreadPtr, caller_sends: bool, payload_edp_idx: EndpointIdx },
    /// Thread creation that starts the new thread with `regs`, using floating point when `uses_fp`, and the optional endpoint at
    /// `edp_idx`.
    NewThread { regs: Registers, uses_fp: bool, edp_idx: Option<EndpointIdx> },
    /// Endpoint creation that installs the new endpoint at descriptor `edp_idx`.
    NewEndpoint { edp_idx: EndpointIdx },
    /// Thread exit that has released every descriptor below `next`.
    ThreadExit { next: EndpointIdx },
    /// Exit of a process's last thread while its page table is write-locked: 4k leaves are being unmapped,
    /// and `flushed` records that the released translations are gone from every cpu.
    ThreadExitReclaim { flushed: bool },
    /// Exit of a process's last thread after the thread's and the process's quota of size `returned` and of every
    /// smaller size went back to their container.
    ThreadExitQuota { returned: PageSize },

    /// Exit of a process's last thread after its page table is empty and unlocked, before the thread is destroyed.
    ThreadExitTablesEmptied,
    /// Kill of a child's subtree while the killer works on the marked process `prc_ptr`.
    KillProcess { prc_ptr: RwLockProcessPtr, stage: KillStage },
    /// Kill of a child container's subtree while the killer works on the marked container `ctn_ptr`.
    KillContainer { ctn_ptr: RwLockContainerPtr, stage: ContainerKillStage },
}

/// The peer of the IPC rendezvous that `progress` records in flight.
pub open spec fn progress_peer_of(progress: Option<SyscallProgress>) -> Option<RwLockThreadPtr> {
    match progress {
        Some(SyscallProgress::IpcPages { peer, .. }) => Some(peer),
        Some(SyscallProgress::IpcEndpoint { peer, .. }) => Some(peer),
        Some(SyscallProgress::Share4k { origin: Share4kOrigin::IpcPages { peer }, .. }) => Some(peer),
        _ => None,
    }
}

pub struct Thread {
    /// Set once by the exit of its process's last thread, after the process's tables were released; never cleared.
    pub exited: Ghost<bool>,
    pub state: ThreadState,
    /// Whether the thread uses the extended registers (x87, SSE, AVX, AVX-512); fixed when the thread is created.
    pub uses_fp: bool,
    /// The thread's FP save area; it holds the thread's extended registers whenever the thread uses them and is not RUNNING.
    pub fp_area: FpAreaSlot,
    /// The upstream caller currently served by this thread, if any.
    pub caller: Option<RwLockThreadPtr>,
    /// The downstream callee while this thread is waiting for a reply.
    pub callee: Option<RwLockThreadPtr>,
    /// Position in the IPC call chain: one more than its caller's.
    pub call_depth: Ghost<nat>,

    pub owning_ctn: RwLockContainerPtr,
    pub ctn_depth: usize,
    pub sched_linkedlist_node: ExternalNode<RwLockThreadPtr>,
    /// The cpu this thread last ran on; a cross-container wakeup queues it on that cpu's shard.
    pub last_cpu: CpuId,

    pub owning_prc: RwLockProcessPtr,
    pub prc_depth: usize,
    pub prc_pt_ptr: RwLockPageTableRoot,
    pub prc_linkedlist_node: ExternalNode<RwLockThreadPtr>,

    /// The thread's own quota, separate from its process's quota; `syscall_alloc_thread_quota_4k`, `_2m` and `_1g` move
    /// quota from the process to the thread.
    pub quota_4k: usize,
    pub quota_2m: usize,
    pub quota_1g: usize,

    /// Pages pulled from the allocator but not yet retyped. These caches may
    /// be non-empty only while this thread is write-locked.
    pub temp_allc_cache_4k: Ghost<Set<PagePtr>>,
    pub temp_allc_cache_2m: Ghost<Set<PagePtr>>,
    pub temp_allc_cache_1g: Ghost<Set<PagePtr>>,

    pub edp_descriptors: Array<Option<RwLockEndpointPtr>, MAX_NUM_ENDPOINT_DESCRIPTORS>,
    pub blocking_edp_ptr: Option<RwLockEndpointPtr>,
    pub blocking_edp_idx: Option<EndpointIdx>,
    pub edp_linkedlist_node: ExternalNode<RwLockThreadPtr>,
    pub ipc_payload: IpcPayload,
    /// The descriptor slot whose endpoint receives this thread's page faults as calls; None ends the thread at a page fault.
    /// Written only by the thread itself (`set_pager`) under its own lock.
    pub pager_edp_idx: Option<EndpointIdx>,

    /// The syscall result left for this thread when another thread scheduled it out of an endpoint queue or a reply wait;
    /// `Some` only while it is SCHEDULED.
    pub pending_ret: Option<RetValueType>,
    /// The saved user registers; the permission is parked here whenever the thread is not RUNNING.
    pub trap_frame: TrapFrameSlot,

    pub upper_ctn_seq: Ghost<Seq<RwLockContainerPtr>>,

    /// Pages freed to the direct container whose quota has not yet been
    /// batch-returned (free path; batched on wunlock).
    pub direct_free_quota_pending_4k: Ghost<usize>,
    pub direct_free_quota_pending_2m: Ghost<usize>,
    pub direct_free_quota_pending_1g: Ghost<usize>,

    /// Per upper-container depth: pages freed to indirect containers whose
    /// quota has not yet been batch-returned.
    pub indirect_free_quota_pending_4k: Ghost<Seq<usize>>,
    pub indirect_free_quota_pending_2m: Ghost<Seq<usize>>,
    pub indirect_free_quota_pending_1g: Ghost<Seq<usize>>,

    /// Some only while this thread is write-locked by its running syscall.
    pub syscall_progress: Ghost<Option<SyscallProgress>>,
    /// The PCID this thread claimed for the process it is creating and has not yet given to it; Some only while this
    /// thread is write-held.
    pub reserved_pcid: Ghost<Option<Pcid>>,
}

/// Proof-only state of a thread lock; kernel-internal and not projected to the user view.
pub ghost struct ThreadGhost {}

pub type ThreadRwLock = LockCell<Thread, (), ThreadGhost, THREAD_HAS_KILL_STATE>;
pub type ThreadLockedMap = LockedMap<RwLockThreadPtr, Thread, (), ThreadGhost, THREAD_HAS_KILL_STATE>;

pub ghost struct ThreadU {
    pub lock_state: LockStateU,
    pub state: ThreadState,
    pub caller: Option<RwLockThreadPtr>,
    pub callee: Option<RwLockThreadPtr>,
    pub owning_ctn: RwLockContainerPtr,
    pub owning_prc: RwLockProcessPtr,
    pub last_cpu: CpuId,
    pub quota_4k: usize,
    pub quota_2m: usize,
    pub quota_1g: usize,
    pub edp_descriptors: Seq<Option<RwLockEndpointPtr>>,
    pub blocking_edp_ptr: Option<RwLockEndpointPtr>,
    pub ipc_payload: IpcPayload,
    pub pager_edp_idx: Option<EndpointIdx>,
    pub pending_ret: Option<RetValueType>,
    pub regs: Registers,
    /// The thread's extended registers; `None` for a thread created without floating point, and for a killed or zombie thread, whose content was dropped.
    pub fp: Option<FpState>,
    pub syscall_progress: Option<SyscallProgress>,
    pub being_killed: bool,
}

impl UserViewHasKillState for ThreadU {
    open spec fn killed(&self) -> bool { self.being_killed }
}

impl Thread {
    /// Boot-only fresh root thread: RUNNING on CPU 0 with endpoint 0 set. The
    /// caller retypes it into its page before taking any intrusive node.
    pub fn new_boot_root(owning_container: RwLockContainerPtr, owning_proc: RwLockProcessPtr, proc_pagetable_ptr: RwLockPageTableRoot, edp_ptr: RwLockEndpointPtr,
        scheduler_linkedlist_node: ExternalNode<RwLockThreadPtr>, proc_linkedlist_node: ExternalNode<RwLockThreadPtr>, endpoint_linkedlist_node: ExternalNode<RwLockThreadPtr>, trap_frame: TrapFrameSlot,
        uses_fp: bool, fp_area: FpAreaSlot)
        -> (ret: Self)
        requires
            scheduler_linkedlist_node.is_init(),
            proc_linkedlist_node.is_init(),
            endpoint_linkedlist_node.is_init(),
            trap_frame.is_none(),
            uses_fp ==> fp_area.valid() && fp_area.view() == fp_init_state(),
        ensures
            ret.lock_minor_prefix() == Seq::<usize>::empty(),
            ret.inv(),
            !ret.exited.view(),
            ret.state == (ThreadState::RUNNING { cpu_id: 0 }),
            ret.last_cpu == 0,
            ret.uses_fp == uses_fp,
            ret.fp_area == fp_area,
            ret.current_lock_major() == THREAD_LOCK_MAJOR,
            ret.owning_ctn == owning_container,
            ret.ctn_depth == 0,
            ret.owning_prc == owning_proc,
            ret.prc_depth == 0,
            ret.prc_pt_ptr == proc_pagetable_ptr,
            ret.upper_ctn_seq.view() == Seq::<RwLockContainerPtr>::empty(),
            ret.edp_descriptors.spec_index(0) == Some(edp_ptr),
            forall|edp_idx: EndpointIdx| #![trigger ret.edp_descriptors.spec_index(edp_idx)] edp_idx_valid(edp_idx) && edp_idx != 0 ==> ret.edp_descriptors.spec_index(edp_idx) is None,
            ret.ipc_payload is Empty,
            ret.pager_edp_idx is None,
            ret.pending_ret is None,
            ret.caller is None,
            ret.callee is None,
            ret.trap_frame.is_none(),
            ret.trap_frame.addr() == trap_frame.addr(),
            ret.blocking_edp_ptr is None,
            ret.blocking_edp_idx is None,
            ret.free_quota_pending_empty(),
            ret.syscall_progress.view() is None,
            ret.reserved_pcid.view() is None,
            ret.temp_alloc_empty(),
            ret.quota_4k == 0,
            ret.quota_2m == 0,
            ret.quota_1g == 0,
            ret.edp_linkedlist_node.is_init(),
            ret.sched_linkedlist_node.is_init(),
            ret.prc_linkedlist_node.is_init(),
            ret.sched_linkedlist_node == scheduler_linkedlist_node,
            ret.prc_linkedlist_node == proc_linkedlist_node,
            ret.edp_linkedlist_node == endpoint_linkedlist_node,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let mut thread = Self::new_fresh(owning_container, 0, owning_proc, 0, proc_pagetable_ptr, Ghost(Seq::empty()), scheduler_linkedlist_node, proc_linkedlist_node, endpoint_linkedlist_node,
            trap_frame, uses_fp, fp_area);
        thread.edp_descriptors.set(0, Some(edp_ptr));
        thread
    }

    pub open spec fn non_ipc_fields_unchanged(&self, other: &Self) -> bool {
        &&& self.exited == other.exited
        &&& self.owning_ctn == other.owning_ctn
        &&& self.call_depth == other.call_depth
        &&& self.syscall_progress == other.syscall_progress
        &&& self.reserved_pcid == other.reserved_pcid
        &&& self.ctn_depth == other.ctn_depth
        &&& self.sched_linkedlist_node.addr() == other.sched_linkedlist_node.addr()
        &&& self.last_cpu == other.last_cpu
        &&& self.owning_prc == other.owning_prc
        &&& self.prc_depth == other.prc_depth
        &&& self.prc_pt_ptr == other.prc_pt_ptr
        &&& self.prc_linkedlist_node.addr() == other.prc_linkedlist_node.addr()
        &&& self.prc_linkedlist_node.is_init() == other.prc_linkedlist_node.is_init()
        &&& self.quota_4k == other.quota_4k
        &&& self.quota_2m == other.quota_2m
        &&& self.quota_1g == other.quota_1g
        &&& self.temp_allc_cache_4k == other.temp_allc_cache_4k
        &&& self.temp_allc_cache_2m == other.temp_allc_cache_2m
        &&& self.temp_allc_cache_1g == other.temp_allc_cache_1g
        &&& self.edp_descriptors == other.edp_descriptors
        &&& self.pager_edp_idx == other.pager_edp_idx
        &&& self.edp_linkedlist_node.addr() == other.edp_linkedlist_node.addr()
        &&& self.upper_ctn_seq == other.upper_ctn_seq
        &&& self.free_quota_pending_fields_unchanged(other)
    }

    pub open spec fn free_quota_pending_fields_unchanged(&self, other: &Self) -> bool {
        &&& self.direct_free_quota_pending_4k == other.direct_free_quota_pending_4k
        &&& self.direct_free_quota_pending_2m == other.direct_free_quota_pending_2m
        &&& self.direct_free_quota_pending_1g == other.direct_free_quota_pending_1g
        &&& self.indirect_free_quota_pending_4k == other.indirect_free_quota_pending_4k
        &&& self.indirect_free_quota_pending_2m == other.indirect_free_quota_pending_2m
        &&& self.indirect_free_quota_pending_1g == other.indirect_free_quota_pending_1g
    }

    pub open spec fn free_quota_pending_empty(&self) -> bool {
        &&& self.direct_free_quota_pending_4k.view() == 0
        &&& self.direct_free_quota_pending_2m.view() == 0
        &&& self.direct_free_quota_pending_1g.view() == 0
        &&& forall|i: int|
            #![trigger self.indirect_free_quota_pending_4k.view().spec_index(i)]
            0 <= i < self.indirect_free_quota_pending_4k.view().len()
                ==>
                self.indirect_free_quota_pending_4k.view().spec_index(i) == 0
        &&& forall|i: int|
            #![trigger self.indirect_free_quota_pending_2m.view().spec_index(i)]
            0 <= i < self.indirect_free_quota_pending_2m.view().len()
                ==>
                self.indirect_free_quota_pending_2m.view().spec_index(i) == 0
        &&& forall|i: int|
            #![trigger self.indirect_free_quota_pending_1g.view().spec_index(i)]
            0 <= i < self.indirect_free_quota_pending_1g.view().len()
                ==>
                self.indirect_free_quota_pending_1g.view().spec_index(i) == 0
    }

    /// Construct a fresh Thread for retype operations.
    /// State is RUNNING{cpu_id: 0} (not waiting, not SCHEDULED).
    /// All endpoint fields are None/empty, all pending quotas are 0,
    /// caller/callee are None, linkedlist nodes are init; the trap-frame slot `trap_frame` is empty, as a RUNNING thread holds
    /// no frame permission.
    pub fn new_fresh(owning_container: RwLockContainerPtr, container_depth: usize, owning_proc: RwLockProcessPtr, process_depth: usize, proc_pagetable_ptr: RwLockPageTableRoot, upper_container_seq: Ghost<Seq<RwLockContainerPtr>>,
        scheduler_linkedlist_node: ExternalNode<RwLockThreadPtr>, proc_linkedlist_node: ExternalNode<RwLockThreadPtr>, endpoint_linkedlist_node: ExternalNode<RwLockThreadPtr>, trap_frame: TrapFrameSlot,
        uses_fp: bool, fp_area: FpAreaSlot)
        -> (ret: Self)
        requires
            upper_container_seq.view().len() == container_depth,
            scheduler_linkedlist_node.is_init(),
            proc_linkedlist_node.is_init(),
            endpoint_linkedlist_node.is_init(),
            trap_frame.is_none(),
            uses_fp ==> fp_area.valid() && fp_area.view() == fp_init_state(),
        ensures
            ret.lock_minor_prefix() == Seq::<usize>::empty(),
            ret.inv(),
            !ret.exited.view(),
            ret.state == (ThreadState::RUNNING { cpu_id: 0 }),
            ret.last_cpu == 0,
            ret.uses_fp == uses_fp,
            ret.fp_area == fp_area,
            ret.current_lock_major() == THREAD_LOCK_MAJOR,
            ret.owning_ctn == owning_container,
            ret.ctn_depth == container_depth,
            ret.owning_prc == owning_proc,
            ret.prc_depth == process_depth,
            ret.prc_pt_ptr == proc_pagetable_ptr,
            ret.upper_ctn_seq.view() == upper_container_seq.view(),
            !ret.state.is_endpoint_waiting(),
            (ret.state is WAITING_REPLY) == false,
            (ret.state is SCHEDULED) == false,
            ret.caller is None,
            ret.callee is None,
            ret.prc_linkedlist_node.is_init(),
            ret.sched_linkedlist_node.is_init(),
            ret.sched_linkedlist_node == scheduler_linkedlist_node,
            ret.prc_linkedlist_node == proc_linkedlist_node,
            ret.edp_linkedlist_node == endpoint_linkedlist_node,
            ret.blocking_edp_ptr is None,
            ret.blocking_edp_idx is None,
            forall|edp_idx: EndpointIdx| #![trigger ret.edp_descriptors.spec_index(edp_idx)] edp_idx_valid(edp_idx) ==> ret.edp_descriptors.spec_index(edp_idx) is None,
            ret.edp_descriptors.view() == Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| None),
            ret.ipc_payload is Empty,
            ret.pager_edp_idx is None,
            ret.pending_ret is None,
            ret.trap_frame.is_none(),
            ret.trap_frame.addr() == trap_frame.addr(),
            ret.free_quota_pending_empty(),
            ret.syscall_progress.view() is None,
            ret.reserved_pcid.view() is None,
            ret.temp_alloc_empty(),
            ret.quota_4k == 0,
            ret.quota_2m == 0,
            ret.quota_1g == 0,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let endpoint_descriptors: Array<Option<RwLockEndpointPtr>, MAX_NUM_ENDPOINT_DESCRIPTORS> = Array::new_with_init_value(None);
        proof { assert_seqs_equal!(endpoint_descriptors.view() == Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| None), i => {}); }
        let ret = Self {
            exited: Ghost(false),
            state: ThreadState::RUNNING { cpu_id: 0 }, uses_fp, fp_area, caller: None, callee: None, call_depth: Ghost(0), owning_ctn: owning_container, ctn_depth: container_depth,
            sched_linkedlist_node: scheduler_linkedlist_node, last_cpu: 0, owning_prc: owning_proc, prc_depth: process_depth, prc_pt_ptr: proc_pagetable_ptr,
            prc_linkedlist_node: proc_linkedlist_node, quota_4k: 0, quota_2m: 0, quota_1g: 0, temp_allc_cache_4k: Ghost(Set::empty()),
            temp_allc_cache_2m: Ghost(Set::empty()), temp_allc_cache_1g: Ghost(Set::empty()), edp_descriptors: endpoint_descriptors, blocking_edp_ptr: None,
            blocking_edp_idx: None, edp_linkedlist_node: endpoint_linkedlist_node, ipc_payload: IpcPayload::Empty, pager_edp_idx: None, pending_ret: None,
            trap_frame, upper_ctn_seq: upper_container_seq, direct_free_quota_pending_4k: Ghost(0), direct_free_quota_pending_2m: Ghost(0),
            direct_free_quota_pending_1g: Ghost(0), indirect_free_quota_pending_4k: Ghost(Seq::new(container_depth as nat, |i: int| 0usize)),
            indirect_free_quota_pending_2m: Ghost(Seq::new(container_depth as nat, |i: int| 0usize)),
            indirect_free_quota_pending_1g: Ghost(Seq::new(container_depth as nat, |i: int| 0usize)), syscall_progress: Ghost(None), reserved_pcid: Ghost(None),
        };
        ret
    }

    /// In-place RUNNING -> SCHEDULED transition for a freshly retyped thread. Both
    /// intrusive nodes are taken here so their addresses are the in-page ones; `initial_regs` is written through the raw frame
    /// permission `frame`, which is then sealed and parked.
    pub fn fresh_to_scheduled(&mut self, thrd_ptr: RwLockThreadPtr, cpu_id: CpuId, frame: Tracked<PointsTo<Registers>>, initial_regs: &Registers)
        -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>, usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
        requires
            old(self).inv(),
            old(self).state is RUNNING,
            old(self).syscall_progress.view() is None,
            old(self).sched_linkedlist_node.is_init(),
            old(self).prc_linkedlist_node.is_init(),
            index_valid(NUM_CPUS, cpu_id),
            frame.view().addr() == old(self).trap_frame.addr(),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread {
                state: final(self).state, last_cpu: final(self).last_cpu, trap_frame: final(self).trap_frame,
                sched_linkedlist_node: final(self).sched_linkedlist_node, prc_linkedlist_node: final(self).prc_linkedlist_node,
                ..*old(self)
            }),
            final(self).state == (ThreadState::SCHEDULED { cpu_id }),
            final(self).last_cpu == cpu_id,
            final(self).current_lock_major() == THREAD_SCHEDULED_LOCK_MAJOR,
            final(self).trap_frame.view() == Some(*initial_regs),
            final(self).trap_frame.addr() == old(self).trap_frame.addr(),
            !final(self).sched_linkedlist_node.is_init(),
            !final(self).prc_linkedlist_node.is_init(),
            final(self).sched_linkedlist_node.addr() == old(self).sched_linkedlist_node.addr(),
            final(self).prc_linkedlist_node.addr() == old(self).prc_linkedlist_node.addr(),
            ret.0 == final(self).sched_linkedlist_node.addr(),
            ret.1.view().is_init(),
            ret.1.view().addr() == ret.0,
            ret.1.view().value().view() == thrd_ptr,
            ret.2 == final(self).prc_linkedlist_node.addr(),
            ret.3.view().is_init(),
            ret.3.view().addr() == ret.2,
            ret.3.view().value().view() == thrd_ptr,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let (sched_node_addr, mut sched_node_perm) = self.sched_linkedlist_node.take();
        node_update_value(sched_node_addr, &mut sched_node_perm, thrd_ptr);
        let (process_node_addr, mut process_node_perm) = self.prc_linkedlist_node.take();
        node_update_value(process_node_addr, &mut process_node_perm, thrd_ptr);
        let tracked mut frame_perm = frame.get();
        PPtr::<Registers>::from_usize(self.trap_frame.addr()).write(Tracked(&mut frame_perm), *initial_regs);
        let tracked sealed = TrapFramePerm::new(frame_perm);
        self.trap_frame.put(Tracked(sealed));
        self.state = ThreadState::SCHEDULED { cpu_id };
        self.last_cpu = cpu_id;
        (sched_node_addr, sched_node_perm, process_node_addr, process_node_perm)
    }
}

impl Thread {
    pub fn consume_staged_4k(&mut self, pg_ptr: PagePtr)
        requires
            old(self).temp_allc_cache_4k.view().contains(pg_ptr),
            old(self).quota_4k >= 1,
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            old(self).inv() ==> final(self).inv(),
            *final(self) == (Thread { quota_4k: final(self).quota_4k, temp_allc_cache_4k: final(self).temp_allc_cache_4k, ..*old(self) }),
            final(self).temp_allc_cache_4k.view() == old(self).temp_allc_cache_4k.view().remove(pg_ptr),
            final(self).temp_allc_cache_4k.view().len() == old(self).temp_allc_cache_4k.view().len() - 1,
            final(self).quota_4k == old(self).quota_4k - 1,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let ghost old_cache = self.temp_allc_cache_4k.view();
        self.temp_allc_cache_4k = Ghost(old_cache.remove(pg_ptr));
        self.quota_4k = self.quota_4k - 1;
    }

    pub fn running_to_scheduled(&mut self, thrd_ptr: RwLockThreadPtr, cpu_id: CpuId, frame: Tracked<TrapFramePerm>) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
        requires
            old(self).inv(),
            old(self).state is RUNNING,
            old(self).syscall_progress.view() is None,
            index_valid(NUM_CPUS, cpu_id),
            frame.view().addr() == old(self).trap_frame.addr(),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread { state: final(self).state, pending_ret: final(self).pending_ret, trap_frame: final(self).trap_frame, sched_linkedlist_node: final(self).sched_linkedlist_node, ..*old(self) }),
            final(self).sched_linkedlist_node.addr() == old(self).sched_linkedlist_node.addr(),
            final(self).pending_ret is None,
            final(self).state == (ThreadState::SCHEDULED { cpu_id }),
            final(self).trap_frame.view() == Some(frame.view().value()),
            final(self).trap_frame.addr() == old(self).trap_frame.addr(),
            ret.0 == final(self).sched_linkedlist_node.addr(),
            ret.1.view().is_init(),
            ret.1.view().addr() == ret.0,
            ret.1.view().value().view() == thrd_ptr,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.trap_frame.put(frame);
        let (node_addr, mut node_perm) = self.sched_linkedlist_node.take();
        node_update_value(node_addr, &mut node_perm, thrd_ptr);
        self.state = ThreadState::SCHEDULED { cpu_id };
        (node_addr, node_perm)
    }

    pub fn scheduled_to_running(&mut self, cpu_id: CpuId, node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>) -> (ret: (Option<RetValueType>, usize, Tracked<TrapFramePerm>))
        requires
            old(self).inv(),
            old(self).state is SCHEDULED,
            index_valid(NUM_CPUS, cpu_id),
            node_perm.view().is_init(),
            node_perm.view().addr() == old(self).sched_linkedlist_node.addr(),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread {
                state: final(self).state, pending_ret: final(self).pending_ret, trap_frame: final(self).trap_frame, sched_linkedlist_node: final(self).sched_linkedlist_node,
                last_cpu: cpu_id, ..*old(self)
            }),
            final(self).sched_linkedlist_node.addr() == old(self).sched_linkedlist_node.addr(),
            final(self).pending_ret is None,
            ret.0 == old(self).pending_ret,
            final(self).state == (ThreadState::RUNNING { cpu_id }),
            final(self).trap_frame.is_none(),
            final(self).trap_frame.addr() == old(self).trap_frame.addr(),
            ret.1 == old(self).trap_frame.addr(),
            ret.2.view().addr() == old(self).trap_frame.addr(),
            ret.2.view().value() == old(self).trap_frame.view()->Some_0,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.sched_linkedlist_node.put(node_perm);
        let (frame_addr, frame) = self.trap_frame.take();
        let ret = self.pending_ret;
        self.pending_ret = None;
        self.state = ThreadState::RUNNING { cpu_id };
        self.last_cpu = cpu_id;
        (ret, frame_addr, frame)
    }

    /// Retargets a queued thread to shard `cpu_id`; its scheduler node stays with the run queue.
    pub fn move_scheduled(&mut self, cpu_id: CpuId)
        requires
            old(self).inv(),
            old(self).state is SCHEDULED,
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread { state: ThreadState::SCHEDULED { cpu_id }, ..*old(self) }),
    { proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); } self.state = ThreadState::SCHEDULED { cpu_id }; }

    /// Move the running thread into an endpoint wait queue and hand its
    /// intrusive endpoint node to the queue owner.
    pub fn block_on_endpoint(&mut self, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload,
        frame: Tracked<TrapFramePerm>) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
        requires
            old(self).inv(),
            old(self).state is RUNNING,
            old(self).syscall_progress.view() is None,
            frame.view().addr() == old(self).trap_frame.addr(),
            waiting_state.is_endpoint_waiting(),
            waiting_state is RECEIVING_CALL ==> old(self).caller is None,
            payload.wf(),
            edp_idx_valid(edp_idx),
            old(self).edp_descriptors.spec_index(edp_idx) == Some(edp_ptr),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            final(self).non_ipc_fields_unchanged(old(self)),
            *final(self) == (Thread {
                state: waiting_state, blocking_edp_ptr: Some(edp_ptr), blocking_edp_idx: Some(edp_idx), ipc_payload: payload,
                trap_frame: final(self).trap_frame, edp_linkedlist_node: final(self).edp_linkedlist_node, ..*old(self)
            }),
            !final(self).edp_linkedlist_node.is_init(),
            final(self).state == waiting_state,
            final(self).blocking_edp_ptr == Some(edp_ptr),
            final(self).blocking_edp_idx == Some(edp_idx),
            final(self).ipc_payload =~= payload,
            final(self).trap_frame.view() == Some(frame.view().value()),
            final(self).trap_frame.addr() == old(self).trap_frame.addr(),
            final(self).caller == old(self).caller,
            final(self).syscall_progress == old(self).syscall_progress,
            final(self).callee == old(self).callee,
            final(self).pending_ret == old(self).pending_ret,
            ret.0 == final(self).edp_linkedlist_node.addr(),
            ret.1.view().is_init(),
            ret.1.view().addr() == ret.0,
            ret.1.view().value().view() == thrd_ptr,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let (node_addr, mut node_perm) = self.edp_linkedlist_node.take();
        node_update_value(node_addr, &mut node_perm, thrd_ptr);
        self.blocking_edp_ptr = Some(edp_ptr);
        self.blocking_edp_idx = Some(edp_idx);
        self.ipc_payload = payload;
        self.trap_frame.put(frame);
        self.state = waiting_state;
        (node_addr, node_perm)
    }

    /// Remove an ordinary sender/receiver from its endpoint and prepare its
    /// scheduler node. The saved trap frame remains available for dispatch.
    pub fn endpoint_waiter_to_scheduled(&mut self, thrd_ptr: RwLockThreadPtr, cpu_id: CpuId, result: RetValueType, endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
        requires
            old(self).inv(),
            old(self).state.is_endpoint_waiting(),
            index_valid(NUM_CPUS, cpu_id),
            endpoint_node_perm.view().is_init(),
            endpoint_node_perm.view().addr() == old(self).edp_linkedlist_node.addr(),
            endpoint_node_perm.view().value().view() == thrd_ptr,
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            final(self).non_ipc_fields_unchanged(old(self)),
            final(self).uses_fp == old(self).uses_fp,
            final(self).fp_area == old(self).fp_area,
            final(self).state == (ThreadState::SCHEDULED { cpu_id }),
            final(self).blocking_edp_ptr is None,
            final(self).blocking_edp_idx is None,
            final(self).edp_linkedlist_node.is_init(),
            final(self).sched_linkedlist_node.is_init() == false,
            final(self).pending_ret == Some(result),
            final(self).ipc_payload is Empty,
            final(self).trap_frame == old(self).trap_frame,
            final(self).prc_linkedlist_node == old(self).prc_linkedlist_node,
            final(self).caller == old(self).caller,
            final(self).syscall_progress == old(self).syscall_progress,
            final(self).callee == old(self).callee,
            ret.0 == final(self).sched_linkedlist_node.addr(),
            ret.1.view().is_init(),
            ret.1.view().addr() == ret.0,
            ret.1.view().value().view() == thrd_ptr,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.edp_linkedlist_node.put(endpoint_node_perm);
        let (node_addr, mut node_perm) = self.sched_linkedlist_node.take();
        node_update_value(node_addr, &mut node_perm, thrd_ptr);
        self.blocking_edp_ptr = None;
        self.blocking_edp_idx = None;
        self.ipc_payload = IpcPayload::Empty;
        self.pending_ret = Some(result);
        self.state = ThreadState::SCHEDULED { cpu_id };
        (node_addr, node_perm)
    }

    /// Remove a matched sender/receiver from its endpoint into transit with the rendezvous thread `partner`, recording whether it was sending.
    pub fn endpoint_waiter_to_ipc_transit(&mut self, thrd_ptr: RwLockThreadPtr, partner: RwLockThreadPtr, endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).inv(),
            old(self).state is SENDING || old(self).state is RECEIVING,
            endpoint_node_perm.view().is_init(),
            endpoint_node_perm.view().addr() == old(self).edp_linkedlist_node.addr(),
            endpoint_node_perm.view().value().view() == thrd_ptr,
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            final(self).non_ipc_fields_unchanged(old(self)),
            final(self).uses_fp == old(self).uses_fp,
            final(self).fp_area == old(self).fp_area,
            final(self).state == (ThreadState::IPC_TRANSIT { partner, wait: if old(self).state is SENDING { IpcWait::Send } else { IpcWait::Receive } }),
            final(self).blocking_edp_ptr is None,
            final(self).blocking_edp_idx is None,
            final(self).edp_linkedlist_node.is_init(),
            final(self).sched_linkedlist_node == old(self).sched_linkedlist_node,
            final(self).ipc_payload == old(self).ipc_payload,
            final(self).pending_ret == old(self).pending_ret,
            final(self).trap_frame == old(self).trap_frame,
            final(self).caller == old(self).caller,
            final(self).syscall_progress == old(self).syscall_progress,
            final(self).callee == old(self).callee,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let wait = match self.state { ThreadState::SENDING => IpcWait::Send, _ => IpcWait::Receive };
        self.edp_linkedlist_node.put(endpoint_node_perm);
        self.blocking_edp_ptr = None;
        self.blocking_edp_idx = None;
        self.state = ThreadState::IPC_TRANSIT { partner, wait };
    }

    /// Prepare a peer in IPC transit for its scheduler with the rendezvous result that the current thread also receives.
    pub fn ipc_transit_to_scheduled(&mut self, thrd_ptr: RwLockThreadPtr, cpu_id: CpuId, result: RetValueType) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
        requires
            old(self).inv(),
            old(self).state is IPC_TRANSIT,
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            final(self).non_ipc_fields_unchanged(old(self)),
            final(self).uses_fp == old(self).uses_fp,
            final(self).fp_area == old(self).fp_area,
            final(self).state == (ThreadState::SCHEDULED { cpu_id }),
            final(self).blocking_edp_ptr is None,
            final(self).blocking_edp_idx is None,
            final(self).edp_linkedlist_node == old(self).edp_linkedlist_node,
            final(self).sched_linkedlist_node.is_init() == false,
            final(self).pending_ret == Some(result),
            final(self).ipc_payload is Empty,
            final(self).trap_frame == old(self).trap_frame,
            final(self).caller == old(self).caller,
            final(self).syscall_progress == old(self).syscall_progress,
            final(self).callee == old(self).callee,
            ret.0 == final(self).sched_linkedlist_node.addr(),
            ret.1.view().is_init(),
            ret.1.view().addr() == ret.0,
            ret.1.view().value().view() == thrd_ptr,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let (node_addr, mut node_perm) = self.sched_linkedlist_node.take();
        node_update_value(node_addr, &mut node_perm, thrd_ptr);
        self.ipc_payload = IpcPayload::Empty;
        self.pending_ret = Some(result);
        self.state = ThreadState::SCHEDULED { cpu_id };
        (node_addr, node_perm)
    }

    /// A queued caller has met a receive-call thread. It leaves the endpoint but stays blocked until its callee replies, keeping
    /// the page-fault mark of its call.
    pub fn endpoint_caller_to_waiting_reply(&mut self, thrd_ptr: RwLockThreadPtr, callee_ptr: RwLockThreadPtr, endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).inv(),
            old(self).state is CALLING,
            thrd_ptr != callee_ptr,
            endpoint_node_perm.view().is_init(),
            endpoint_node_perm.view().addr() == old(self).edp_linkedlist_node.addr(),
            endpoint_node_perm.view().value().view() == thrd_ptr,
        ensures
            final(self).lock_minor_prefix() == call_depth_lock_rank(final(self).call_depth.view()),
            final(self).inv(),
            final(self).non_ipc_fields_unchanged(old(self)),
            *final(self) == (Thread {
                state: ThreadState::WAITING_REPLY { in_interrupt: old(self).state->CALLING_in_interrupt }, callee: Some(callee_ptr), blocking_edp_ptr: None,
                blocking_edp_idx: None, edp_linkedlist_node: final(self).edp_linkedlist_node, ..*old(self)
            }),
            final(self).edp_linkedlist_node.is_init(),
            final(self).edp_linkedlist_node.addr() == old(self).edp_linkedlist_node.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let in_interrupt = match self.state { ThreadState::CALLING { in_interrupt } => in_interrupt, _ => false };
        self.edp_linkedlist_node.put(endpoint_node_perm);
        self.blocking_edp_ptr = None;
        self.blocking_edp_idx = None;
        self.callee = Some(callee_ptr);
        self.state = ThreadState::WAITING_REPLY { in_interrupt };
    }

    /// The currently running receive-call thread accepts a queued caller.
    pub fn accept_queued_caller(&mut self, caller_ptr: RwLockThreadPtr, self_ptr: RwLockThreadPtr, caller_depth: Ghost<nat>)
        requires
            old(self).inv(),
            old(self).state is RUNNING,
            old(self).caller is None,
            old(self).callee is None,
            caller_ptr != self_ptr,
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(self) == (Thread { caller: Some(caller_ptr), call_depth: Ghost(caller_depth.view() + 1), ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.caller = Some(caller_ptr);
        self.call_depth = Ghost(caller_depth.view() + 1);
    }

    /// The running caller waits for a reply, marked `in_interrupt` when the page-fault entry made the call, while a previously
    /// blocked receive-call thread takes over its CPU.
    pub fn running_caller_to_waiting_reply(&mut self, callee_ptr: RwLockThreadPtr, self_ptr: RwLockThreadPtr, in_interrupt: bool, frame: Tracked<TrapFramePerm>)
        requires
            old(self).inv(),
            old(self).state is RUNNING,
            old(self).callee is None,
            old(self).syscall_progress.view() is None,
            callee_ptr != self_ptr,
            frame.view().addr() == old(self).trap_frame.addr(),
        ensures
            final(self).lock_minor_prefix() == call_depth_lock_rank(final(self).call_depth.view()),
            final(self).inv(),
            *final(self) == (Thread { state: ThreadState::WAITING_REPLY { in_interrupt }, callee: Some(callee_ptr), trap_frame: final(self).trap_frame, ..*old(self) }),
            final(self).trap_frame.view() == Some(frame.view().value()),
            final(self).trap_frame.addr() == old(self).trap_frame.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.trap_frame.put(frame);
        self.callee = Some(callee_ptr);
        self.state = ThreadState::WAITING_REPLY { in_interrupt };
    }

    /// A blocked receive-call thread becomes the running callee and restores
    /// the register image it saved when entering the endpoint.
    pub fn endpoint_receiver_to_running(&mut self, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, caller_depth: Ghost<nat>, cpu_id: CpuId, endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        -> (ret: (usize, Tracked<TrapFramePerm>))
        requires
            old(self).inv(),
            old(self).state is RECEIVING_CALL,
            old(self).caller is None,
            old(self).callee is None,
            thrd_ptr != caller_ptr,
            index_valid(NUM_CPUS, cpu_id),
            endpoint_node_perm.view().is_init(),
            endpoint_node_perm.view().addr() == old(self).edp_linkedlist_node.addr(),
            endpoint_node_perm.view().value().view() == thrd_ptr,
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread {
                state: ThreadState::RUNNING { cpu_id }, caller: Some(caller_ptr), call_depth: Ghost(caller_depth.view() + 1), blocking_edp_ptr: None,
                blocking_edp_idx: None, edp_linkedlist_node: final(self).edp_linkedlist_node, last_cpu: cpu_id, trap_frame: final(self).trap_frame, ..*old(self)
            }),
            final(self).edp_linkedlist_node.is_init(),
            final(self).edp_linkedlist_node.addr() == old(self).edp_linkedlist_node.addr(),
            final(self).trap_frame.is_none(),
            final(self).trap_frame.addr() == old(self).trap_frame.addr(),
            ret.0 == old(self).trap_frame.addr(),
            ret.1.view().addr() == old(self).trap_frame.addr(),
            ret.1.view().value() == old(self).trap_frame.view()->Some_0,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.edp_linkedlist_node.put(endpoint_node_perm);
        let (frame_addr, frame) = self.trap_frame.take();
        self.blocking_edp_ptr = None;
        self.blocking_edp_idx = None;
        self.caller = Some(caller_ptr);
        self.call_depth = Ghost(caller_depth.view() + 1);
        self.last_cpu = cpu_id;
        self.state = ThreadState::RUNNING { cpu_id };
        (frame_addr, frame)
    }

    /// A caller waiting for its reply takes over the replying callee's CPU and restores the register image it
    /// saved when it called.
    pub fn waiting_reply_to_running(&mut self, cpu_id: CpuId) -> (ret: (usize, Tracked<TrapFramePerm>))
        requires
            old(self).inv(),
            old(self).state is WAITING_REPLY,
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread { state: ThreadState::RUNNING { cpu_id }, callee: None, last_cpu: cpu_id, trap_frame: final(self).trap_frame, ..*old(self) }),
            final(self).trap_frame.is_none(),
            final(self).trap_frame.addr() == old(self).trap_frame.addr(),
            ret.0 == old(self).trap_frame.addr(),
            ret.1.view().addr() == old(self).trap_frame.addr(),
            ret.1.view().value() == old(self).trap_frame.view()->Some_0,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let (frame_addr, frame) = self.trap_frame.take();
        self.callee = None;
        self.last_cpu = cpu_id;
        self.state = ThreadState::RUNNING { cpu_id };
        (frame_addr, frame)
    }

    /// A caller waiting for its reply is woken on shard `cpu_id` with `result` because its callee exited.
    pub fn waiting_reply_to_scheduled(&mut self, thrd_ptr: RwLockThreadPtr, cpu_id: CpuId, result: RetValueType) -> (ret: (usize, Tracked<PointsTo<Node<RwLockThreadPtr>>>))
        requires
            old(self).inv(),
            old(self).state is WAITING_REPLY,
            index_valid(NUM_CPUS, cpu_id),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread {
                state: ThreadState::SCHEDULED { cpu_id }, callee: None, pending_ret: Some(result), sched_linkedlist_node: final(self).sched_linkedlist_node, ..*old(self)
            }),
            !final(self).sched_linkedlist_node.is_init(),
            final(self).sched_linkedlist_node.addr() == old(self).sched_linkedlist_node.addr(),
            ret.0 == final(self).sched_linkedlist_node.addr(),
            ret.1.view().is_init(),
            ret.1.view().addr() == ret.0,
            ret.1.view().value().view() == thrd_ptr,
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let (node_addr, mut node_perm) = self.sched_linkedlist_node.take();
        node_update_value(node_addr, &mut node_perm, thrd_ptr);
        self.callee = None;
        self.pending_ret = Some(result);
        self.state = ThreadState::SCHEDULED { cpu_id };
        (node_addr, node_perm)
    }

    /// The running callee drops its recorded caller after replying to it; a killed callee, or a callee being turned into a
    /// dangling thread, drops it once the caller is woken or reclaimed. Without a caller its call depth is 0.
    pub fn release_caller(&mut self)
        requires
            old(self).inv(),
            old(self).state is RUNNING || old(self).state is KILLED || old(self).state is WAITING_REPLY,
            old(self).caller is Some,
        ensures
            old(self).state.is_reply_waiting() ==> final(self).lock_minor_prefix() == call_depth_lock_rank(0),
            !old(self).state.is_reply_waiting() ==> final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(self) == (Thread { caller: None, call_depth: Ghost(0), ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.caller = None;
        self.call_depth = Ghost(0);
    }

    /// A killer took this thread off its scheduler shard.
    pub fn scheduled_to_killed(&mut self, scheduler_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).inv(),
            old(self).state is SCHEDULED,
            !old(self).prc_linkedlist_node.is_init(),
            scheduler_node_perm.view().is_init(),
            scheduler_node_perm.view().addr() == old(self).sched_linkedlist_node.addr(),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread { state: ThreadState::KILLED, pending_ret: None, sched_linkedlist_node: final(self).sched_linkedlist_node, ..*old(self) }),
            final(self).sched_linkedlist_node.is_init(),
            final(self).sched_linkedlist_node.addr() == old(self).sched_linkedlist_node.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.sched_linkedlist_node.put(scheduler_node_perm);
        self.pending_ret = None;
        self.state = ThreadState::KILLED;
    }

    /// A killer took this thread out of its blocking endpoint's queue.
    pub fn endpoint_waiter_to_killed(&mut self, endpoint_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).inv(),
            old(self).state.is_endpoint_waiting(),
            !old(self).prc_linkedlist_node.is_init(),
            endpoint_node_perm.view().is_init(),
            endpoint_node_perm.view().addr() == old(self).edp_linkedlist_node.addr(),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread {
                state: ThreadState::KILLED, blocking_edp_ptr: None, blocking_edp_idx: None, edp_linkedlist_node: final(self).edp_linkedlist_node, ..*old(self)
            }),
            final(self).edp_linkedlist_node.is_init(),
            final(self).edp_linkedlist_node.addr() == old(self).edp_linkedlist_node.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.edp_linkedlist_node.put(endpoint_node_perm);
        self.blocking_edp_ptr = None;
        self.blocking_edp_idx = None;
        self.state = ThreadState::KILLED;
    }

    /// A killer forced the CPU running this thread to idle.
    pub fn running_to_killed(&mut self, frame: Tracked<TrapFramePerm>)
        requires
            old(self).inv(),
            old(self).state is RUNNING,
            old(self).syscall_progress.view() is None,
            !old(self).prc_linkedlist_node.is_init(),
            frame.view().addr() == old(self).trap_frame.addr(),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread { state: ThreadState::KILLED, trap_frame: final(self).trap_frame, ..*old(self) }),
            final(self).trap_frame.view() == Some(frame.view().value()),
            final(self).trap_frame.addr() == old(self).trap_frame.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.trap_frame.put(frame);
        self.state = ThreadState::KILLED;
    }

    /// The running thread becomes a zombie: its frame goes back into its page, and it keeps everything else until a killer reclaims it.
    pub fn running_to_zombie(&mut self, frame: Tracked<TrapFramePerm>)
        requires
            old(self).inv(),
            old(self).state is RUNNING,
            old(self).syscall_progress.view() is None,
            frame.view().addr() == old(self).trap_frame.addr(),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread { state: ThreadState::ZOMBIE, trap_frame: final(self).trap_frame, ..*old(self) }),
            final(self).trap_frame.view() == Some(frame.view().value()),
            final(self).trap_frame.addr() == old(self).trap_frame.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.trap_frame.put(frame);
        self.state = ThreadState::ZOMBIE;
    }

    /// A killer kills a zombie, which no cpu runs and no queue holds.
    pub fn zombie_to_killed(&mut self)
        requires
            old(self).inv(),
            old(self).state is ZOMBIE,
            !old(self).prc_linkedlist_node.is_init(),
        ensures
            final(self).lock_minor_prefix() == Seq::<usize>::empty(),
            final(self).inv(),
            *final(self) == (Thread { state: ThreadState::KILLED, ..*old(self) }),
    { proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); } self.state = ThreadState::KILLED; }

    /// A killed thread waiting for a reply leaves its process as a dangling thread that its callee reclaims: its quota went back
    /// to the process and its process node returns to the thread page; its caller was cut before, and it keeps its descriptors and its callee.
    pub fn waiting_reply_to_dangling(&mut self, proc_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).inv(),
            old(self).state is WAITING_REPLY,
            old(self).caller is None,
            forall|i: int| #![trigger old(self).edp_descriptors.view()[i]] 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS ==> old(self).edp_descriptors.view()[i] is None,
            old(self).temp_alloc_empty(),
            !old(self).prc_linkedlist_node.is_init(),
            proc_node_perm.view().is_init(),
            proc_node_perm.view().addr() == old(self).prc_linkedlist_node.addr(),
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(self) == (Thread { state: ThreadState::DANGLING, quota_4k: 0, quota_2m: 0, quota_1g: 0, prc_linkedlist_node: final(self).prc_linkedlist_node, ..*old(self) }),
            final(self).prc_linkedlist_node.is_init(),
            final(self).prc_linkedlist_node.addr() == old(self).prc_linkedlist_node.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.prc_linkedlist_node.put(proc_node_perm);
        self.quota_4k = 0;
        self.quota_2m = 0;
        self.quota_1g = 0;
        self.state = ThreadState::DANGLING;
    }

    /// A killed dangling thread being destroyed hands back the process node it holds.
    pub fn take_proc_node(&mut self) -> (ret: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).inv(),
            old(self).state is KILLED,
            old(self).prc_linkedlist_node.is_init(),
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(self) == (Thread { prc_linkedlist_node: final(self).prc_linkedlist_node, ..*old(self) }),
            !final(self).prc_linkedlist_node.is_init(),
            final(self).prc_linkedlist_node.addr() == old(self).prc_linkedlist_node.addr(),
            ret.view().is_init(),
            ret.view().addr() == old(self).prc_linkedlist_node.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let (_node_addr, node_perm) = self.prc_linkedlist_node.take();
        node_perm
    }

    /// A dangling thread being freed hands back the process node it holds; it is removed right after, so its invariant is not kept.
    pub fn take_dangling_proc_node(&mut self) -> (ret: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).state is DANGLING,
            old(self).prc_linkedlist_node.is_init(),
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            *final(self) == (Thread { prc_linkedlist_node: final(self).prc_linkedlist_node, ..*old(self) }),
            !final(self).prc_linkedlist_node.is_init(),
            final(self).prc_linkedlist_node.addr() == old(self).prc_linkedlist_node.addr(),
            ret.view().is_init(),
            ret.view().addr() == old(self).prc_linkedlist_node.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        let (_node_addr, node_perm) = self.prc_linkedlist_node.take();
        node_perm
    }

    /// A killed thread leaving its process gives its quota to the process and takes back its process node.
    pub fn killed_leave_process(&mut self, proc_node_perm: Tracked<PointsTo<Node<RwLockThreadPtr>>>)
        requires
            old(self).inv(),
            old(self).state is KILLED,
            old(self).caller is None,
            old(self).temp_alloc_empty(),
            !old(self).prc_linkedlist_node.is_init(),
            proc_node_perm.view().is_init(),
            proc_node_perm.view().addr() == old(self).prc_linkedlist_node.addr(),
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(self) == (Thread { quota_4k: 0, quota_2m: 0, quota_1g: 0, prc_linkedlist_node: final(self).prc_linkedlist_node, ..*old(self) }),
            final(self).prc_linkedlist_node.is_init(),
            final(self).prc_linkedlist_node.addr() == old(self).prc_linkedlist_node.addr(),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.prc_linkedlist_node.put(proc_node_perm);
        self.quota_4k = 0;
        self.quota_2m = 0;
        self.quota_1g = 0;
    }
}

/// A thread that has left its process and container and holds its own process node: a killed caller's dead thread waiting for its
/// callee (DANGLING), or a killed thread waiting to be reclaimed (KILLED). A thread a killer marked is still linked into its process.
pub open spec fn thread_is_dangling(thread_lock: ThreadRwLock) -> bool {
    let thread = thread_lock.view();
    thread.state is DANGLING || (thread.state is KILLED && thread.prc_linkedlist_node.is_init())
}

/// Free-quota pending counters must be zero unless the thread is write-locked.
/// Syscalls accumulate pending frees only under wlock; flushed before wunlock.
#[verifier::opaque]
pub open spec fn thread_free_quota_pending_empty_unless_wlocked(thrd_mp: ThreadLockedMap) -> bool {
    forall|t: RwLockThreadPtr|
        #![trigger thrd_mp.spec_index(t).locking_thread()]
        thrd_mp.dom().contains(t)
            ==>
            !(thrd_mp.spec_index(t).locking_thread() is Write)
            ==>
            thrd_mp.spec_index(t).view().free_quota_pending_empty()
}

impl LockInvTrait for Thread {
    /// The thread's state agrees with its saved registers, its queue nodes, its blocking endpoint, its callee, and its quota.
    open spec fn inv(&self) -> bool {
        let blocking_edp_idx = self.blocking_edp_idx->Some_0;
        let upper_ctn_ptrs = self.upper_ctn_seq.view();
        &&& self.edp_descriptors.wf()
        &&& self.ipc_payload.wf()
        &&& self.pending_ret is Some ==> self.state is SCHEDULED
        // The frame permission is parked in the thread whenever it is not RUNNING.
        &&& !(self.state is RUNNING) ==> self.trap_frame.is_some()
        // A thread that uses the extended registers always has a save area that `xrstor` accepts, holding content of this machine's components.
        &&& self.uses_fp ==> self.fp_area.valid() && fp_state_wf(self.fp_area.view())
        &&& self.state is SCHEDULED ==> index_valid(NUM_CPUS, self.state->SCHEDULED_cpu_id)
        &&& index_valid(NUM_CPUS, self.last_cpu)
        // A thread waiting on an endpoint names it through a valid descriptor.
        &&& self.state.is_endpoint_waiting() == (self.blocking_edp_ptr is Some)
        &&& self.state.is_endpoint_waiting() == (self.blocking_edp_idx is Some)
        &&& self.state.is_endpoint_waiting() ==> edp_idx_valid(blocking_edp_idx)
        &&& self.state.is_endpoint_waiting() ==> self.edp_descriptors.spec_index(blocking_edp_idx) is Some
        &&& self.state.is_endpoint_waiting() ==> self.edp_descriptors.spec_index(blocking_edp_idx)->Some_0 == self.blocking_edp_ptr->Some_0
        // The endpoint-queue node is linked exactly while the thread waits on an endpoint, and the scheduler node exactly
        // while the thread is scheduled.
        &&& self.state.is_endpoint_waiting() == !self.edp_linkedlist_node.is_init()
        &&& (self.state is SCHEDULED) == !self.sched_linkedlist_node.is_init()
        // A thread has a callee exactly while it waits for that callee's reply.
        &&& self.state.is_reply_waiting() == (self.callee is Some)
        // A thread that is not running is inside no syscall.
        &&& self.syscall_progress.view() is Some ==> self.state is RUNNING
        // A dangling thread has no quota and is off its process's thread list.
        &&& self.state is DANGLING ==> self.quota_4k == 0 && self.quota_2m == 0 && self.quota_1g == 0 && self.prc_linkedlist_node.is_init()
        // A thread has a caller exactly when its call depth is not 0.
        &&& (self.caller is None) == (self.call_depth.view() == 0)
        // A dangling thread is a dead thread: it holds no endpoint descriptor; only its callee link is left.
        &&& self.state is DANGLING ==> forall|i: int| #![trigger self.edp_descriptors.view()[i]] 0 <= i < MAX_NUM_ENDPOINT_DESCRIPTORS ==> self.edp_descriptors.view()[i] is None
        // A thread that left its process (dangling, or killed with its process node back) has no caller.
        &&& (self.state is DANGLING || (self.state is KILLED && self.prc_linkedlist_node.is_init())) ==> self.caller is None
        // A thread waiting for a call serves no caller.
        &&& self.state is RECEIVING_CALL ==> self.caller is None
        // The pager endpoint names a valid descriptor slot, which may be empty.
        &&& self.pager_edp_idx matches Some(pager_edp_idx) ==> edp_idx_valid(pager_edp_idx)
        // One entry per ancestor container; the pending-free seqs are indexed the same way.
        &&& upper_ctn_ptrs.len() == self.ctn_depth
        &&& upper_ctn_ptrs.len() == self.indirect_free_quota_pending_4k.view().len()
        &&& upper_ctn_ptrs.len() == self.indirect_free_quota_pending_2m.view().len()
        &&& upper_ctn_ptrs.len() == self.indirect_free_quota_pending_1g.view().len()
        &&& self.quota_covers_temp_alloc()
    }
}

impl Thread {
    pub open spec fn temp_alloc_empty(&self) -> bool {
        &&& self.temp_allc_cache_4k.view().len() == 0
        &&& self.temp_allc_cache_2m.view().len() == 0
        &&& self.temp_allc_cache_1g.view().len() == 0
    }

    /// Each size's quota covers the pages held in that size's temporary allocation cache.
    pub open spec fn quota_covers_temp_alloc(&self) -> bool {
        &&& self.quota_4k >= self.temp_allc_cache_4k.view().len()
        &&& self.quota_2m >= self.temp_allc_cache_2m.view().len()
        &&& self.quota_1g >= self.temp_allc_cache_1g.view().len()
    }
}

pub open spec fn thread_effective_quota_4k(thread_lock: ThreadRwLock) -> int {
    thread_lock.view().quota_4k as int - thread_lock.view().temp_allc_cache_4k.view().len() as int
}

pub open spec fn thread_effective_quota_2m(thread_lock: ThreadRwLock) -> int {
    thread_lock.view().quota_2m as int - thread_lock.view().temp_allc_cache_2m.view().len() as int
}

pub open spec fn thread_effective_quota_1g(thread_lock: ThreadRwLock) -> int {
    thread_lock.view().quota_1g as int - thread_lock.view().temp_allc_cache_1g.view().len() as int
}

/// Temporary allocation caches must be empty unless the thread is write-locked.
#[verifier::opaque]
pub open spec fn thread_temp_alloc_empty_unless_wlocked(thrd_mp: ThreadLockedMap) -> bool {
    forall|t: RwLockThreadPtr|
        #![trigger thrd_mp.spec_index(t).locking_thread()]
        thrd_mp.dom().contains(t)
            ==>
            !(thrd_mp.spec_index(t).locking_thread() is Write)
            ==>
            thrd_mp.spec_index(t).view().temp_alloc_empty()
}

/// A thread that is not write-held has no PCID reservation.
#[verifier::opaque]
pub open spec fn thread_reserved_pcid_none_unless_wlocked(thrd_mp: ThreadLockedMap) -> bool {
    forall|t: RwLockThreadPtr| #![trigger thrd_mp.spec_index(t).locking_thread()]
        thrd_mp.dom().contains(t) ==> !(thrd_mp.spec_index(t).locking_thread() is Write) ==> thrd_mp.spec_index(t).view().reserved_pcid.view() is None
}

#[derive(Clone, Copy)]
#[allow(inconsistent_fields)]
pub enum IpcPayload {
    Message { va: VAddr, len: usize },
    Pages { va_range: VaRange4k },
    Endpoint { edp_idx: EndpointIdx },
    Cpu { cpu_id: CpuId },
    ReceiveCpu,
    Pci { bus: u8, dev: u8, fun: u8 },
    Usize { value: usize },
    /// A page fault of a thread in ring 3, given by the trap glue as untrusted values: the CPU's `error_code`, the fault address
    /// `addr` (CR2) and the faulting instruction `rip`.
    PageFault { error_code: u32, addr: VAddr, rip: VAddr },
    Empty,
}

impl IpcPayload {
    pub open spec fn wf(&self) -> bool {
        match self {
            IpcPayload::Pages { va_range } => va_range.wf(),
            IpcPayload::Cpu { cpu_id } => index_valid(NUM_CPUS, *cpu_id),
            IpcPayload::Endpoint { edp_idx } => edp_idx_valid(*edp_idx),
            IpcPayload::Pci { bus, dev, fun } => pci_bdf_valid(*bus as usize, *dev as usize, *fun as usize),
            _ => true,
        }
    }
}

/// The value a caller in state `caller_state` receives when its callee exits or is killed before replying: a caller blocked by the
/// page-fault entry ends; any other caller fails with ErrorIpcCalleeExited.
pub open spec fn callee_exited_result(caller_state: ThreadState) -> RetValueType {
    if caller_state == (ThreadState::WAITING_REPLY { in_interrupt: true }) { RetValueType::EndThread } else { RetValueType::ErrorIpcCalleeExited }
}

/// The value a waiter in state `waiter_state` receives when a rendezvous dequeues and schedules it with `result`: a caller blocked by
/// the page-fault entry ends; any other waiter receives `result`.
pub open spec fn ipc_rendezvous_waiter_result(waiter_state: ThreadState, result: RetValueType) -> RetValueType {
    if waiter_state == (ThreadState::CALLING { in_interrupt: true }) { RetValueType::EndThread } else { result }
}

impl LockMajorTrait for Thread {
    open spec fn lock_major_1(&self) -> LockMajorId { THREAD_LOCK_MAJOR }
    open spec fn lock_major_2(&self) -> LockMajorId {
        if self.state is DANGLING { THREAD_DANGLING_LOCK_MAJOR } else if self.state.is_reply_waiting() { THREAD_REPLY_WAITING_LOCK_MAJOR } else { THREAD_BLOCKED_LOCK_MAJOR }
    }
    open spec fn lock_major_3(&self) -> LockMajorId { THREAD_SCHEDULED_LOCK_MAJOR }
    open spec fn lock_major_default(&self) -> LockMajorId { if self.state is KILLED { THREAD_KILLED_LOCK_MAJOR } else { THREAD_IPC_TRANSIT_LOCK_MAJOR } }
    open spec fn lock_major_1_predicate(&self) -> bool { self.state is RUNNING }
    open spec fn lock_major_2_predicate(&self) -> bool { self.state.is_endpoint_waiting() || self.state.is_reply_waiting() }
    open spec fn lock_major_3_predicate(&self) -> bool { self.state is SCHEDULED }
    open spec fn lock_major_default_predicate(&self) -> bool { self.state is IPC_TRANSIT || self.state is KILLED || self.state is ZOMBIE }
    // A thread with a callee ranks below its caller: `call_depth` zeros, then 1, so a deeper call depth sorts first.
    #[verifier::opaque]
    open spec fn lock_minor_prefix(&self) -> LockMinorId { if self.state.is_reply_waiting() { call_depth_lock_rank(self.call_depth.view()) } else { Seq::empty() } }
}

/// The lock-minor prefix of a thread with a callee at call depth `depth`: `depth` zeros, then 1.
#[verifier::opaque]
pub open spec fn call_depth_lock_rank(depth: nat) -> LockMinorId { Seq::new(depth, |i: int| 0usize).push(1usize) }

/// A thread with a callee at a greater call depth orders below one at a smaller depth.
pub proof fn call_depth_lock_rank_deeper_implies_ranked_lock_minor_lt(deep: nat, shallow: nat, a: usize, b: usize)
    requires shallow < deep,
    ensures lock_minor_lt(call_depth_lock_rank(deep).push(a), call_depth_lock_rank(shallow).push(b)),
    decreases shallow,
{
    reveal(call_depth_lock_rank);
    if shallow > 0 {
        call_depth_lock_rank_deeper_implies_ranked_lock_minor_lt((deep - 1) as nat, (shallow - 1) as nat, a, b);
        assert(call_depth_lock_rank(deep).push(a).skip(1) =~= call_depth_lock_rank((deep - 1) as nat).push(a));
        assert(call_depth_lock_rank(shallow).push(b).skip(1) =~= call_depth_lock_rank((shallow - 1) as nat).push(b));
    }
}

impl LockOwnerIdTrait for Thread {
    // Only a running thread and an unmarked killed thread carry their container; only a running thread its process.
    open spec fn container_depth(&self) -> LockOwnerId {
        if self.state is RUNNING || self.state is KILLED { LockOwnerId::Some(self.ctn_depth) } else { LockOwnerId::None }
    }

    open spec fn process_depth(&self) -> LockOwnerId {
        if self.state is RUNNING { LockOwnerId::Some(self.prc_depth) } else { LockOwnerId::None }
    }
}
} // verus!
