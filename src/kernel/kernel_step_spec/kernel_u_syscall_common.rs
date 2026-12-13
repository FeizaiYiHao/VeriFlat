use vstd::prelude::*;
use crate::*;

verus! {
/// The cpu and its running thread are write-locked, and the pagetable of the thread's process is locked in either mode.
pub open spec fn current_process_pagetable_op_locked(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_array.spec_index(cpu_id as int);
    let thrd_ptr = cpu.current_thread->Some_0;
    let prc_ptr = u.thread_map.spec_index(thrd_ptr).owning_proc;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.lock_state is WriteLocked
    &&& cpu.current_thread is Some
    &&& u.thread_map.dom().contains(thrd_ptr)
    &&& u.thread_map.spec_index(thrd_ptr).lock_state is WriteLocked
    &&& u.process_map.dom().contains(prc_ptr)
    &&& u.process_map.spec_index(prc_ptr).pagetable is Some
    &&& !(u.process_map.spec_index(prc_ptr).pagetable->Some_0.lock_state is Unlocked)
}

/// A pagetable operation holds its locks and the running thread records a syscall in progress.
pub open spec fn current_process_pagetable_op_in_progress(u: KernelU, cpu_id: CpuId) -> bool {
    &&& current_process_pagetable_op_locked(u, cpu_id)
    &&& u.thread_map.spec_index(u.cpu_array.spec_index(cpu_id as int).current_thread->Some_0).syscall_progress is Some
}

/// At syscall entry the live running cpu runs its live current thread, which belongs to the cpu's current process and
/// has no syscall in progress.
pub open spec fn cpu_runs_live_thread_at_entry(u: KernelU, cpu_id: CpuId) -> bool {
    let cpu = u.cpu_array.spec_index(cpu_id as int);
    let thread = u.thread_map.spec_index(cpu.current_thread->Some_0);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& cpu.state is Running
    &&& !cpu.killed
    &&& cpu.current_process is Some
    &&& cpu.current_thread is Some
    &&& u.process_map.dom().contains(cpu.current_process->Some_0)
    &&& u.thread_map.dom().contains(cpu.current_thread->Some_0)
    &&& thread.owning_proc == cpu.current_process->Some_0
    &&& thread.state == (ThreadState::RUNNING { cpu_id })
    &&& thread.syscall_progress is None
    &&& !thread.killed
}

/// No translation a cpu may use right now and no IOTLB translation names a byte of the `size` frame at `frame`: no 4K, 2M or
/// 1G entry that a valid cpu caches under the non-default PCID of its current process, and no 4K entry that the IOTLB caches
/// for a domain, overlaps `[frame, frame + size)`.
pub open spec fn kernel_u_no_current_translation_overlaps_frame(u: KernelU, size: PageSize, frame: PAddr) -> bool {
    let end = frame + match size { PageSize::SZ4k => 0x1000int, PageSize::SZ2m => 0x200000int, PageSize::SZ1g => 0x40000000int };
    &&& forall|cpu_id: CpuId, pcid: Pcid, va: VAddr| #![trigger u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k.spec_index(va)]
        index_valid(NUM_CPUS, cpu_id) && u.cpu_array.spec_index(cpu_id as int).current_process is Some && u.process_map.dom().contains(u.cpu_array.spec_index(cpu_id as int).current_process->Some_0)
        && u.process_map.spec_index(u.cpu_array.spec_index(cpu_id as int).current_process->Some_0).pcid == pcid && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k.dom().contains(va)
        ==> !(frame < u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k.spec_index(va).addr + 0x1000 && u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_4k.spec_index(va).addr < end)
    &&& forall|cpu_id: CpuId, pcid: Pcid, va: VAddr| #![trigger u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m.spec_index(va)]
        index_valid(NUM_CPUS, cpu_id) && u.cpu_array.spec_index(cpu_id as int).current_process is Some && u.process_map.dom().contains(u.cpu_array.spec_index(cpu_id as int).current_process->Some_0)
        && u.process_map.spec_index(u.cpu_array.spec_index(cpu_id as int).current_process->Some_0).pcid == pcid && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m.dom().contains(va)
        ==> !(frame < u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m.spec_index(va).addr + 0x200000 && u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_2m.spec_index(va).addr < end)
    &&& forall|cpu_id: CpuId, pcid: Pcid, va: VAddr| #![trigger u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g.spec_index(va)]
        index_valid(NUM_CPUS, cpu_id) && u.cpu_array.spec_index(cpu_id as int).current_process is Some && u.process_map.dom().contains(u.cpu_array.spec_index(cpu_id as int).current_process->Some_0)
        && u.process_map.spec_index(u.cpu_array.spec_index(cpu_id as int).current_process->Some_0).pcid == pcid && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g.dom().contains(va)
        ==> !(frame < u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g.spec_index(va).addr + 0x40000000 && u.cpu_tlb.spec_index((cpu_id, pcid)).tlb_1g.spec_index(va).addr < end)
    &&& forall|did: VtdDomainId, va: VAddr| #![trigger u.iommu_tlb.spec_index(did).tlb_4k.spec_index(va)]
        u.iommu_tlb.dom().contains(did) && u.iommu_tlb.spec_index(did).tlb_4k.dom().contains(va) ==> !(frame < u.iommu_tlb.spec_index(did).tlb_4k.spec_index(va).addr + 0x1000 && u.iommu_tlb.spec_index(did).tlb_4k.spec_index(va).addr < end)
}

/// `va` keys an entry of `old_pagetable` in its 4K, 2M or 1G mappings or its window locks that `new_pagetable` no longer keys.
pub open spec fn pagetable_key_dropped(old_pagetable: PageTableU, new_pagetable: PageTableU, va: VAddr) -> bool {
    ||| old_pagetable.mapping_4k.dom().contains(va) && !new_pagetable.mapping_4k.dom().contains(va)
    ||| old_pagetable.mapping_2m.dom().contains(va) && !new_pagetable.mapping_2m.dom().contains(va)
    ||| old_pagetable.mapping_1g.dom().contains(va) && !new_pagetable.mapping_1g.dom().contains(va)
    ||| old_pagetable.pagetable_window_locks.dom().contains(WindowVa { va }) && !new_pagetable.pagetable_window_locks.dom().contains(WindowVa { va })
}

/// `va` keys an entry of `pt` in its 4K, 2M or 1G mappings or its window locks.
pub open spec fn pagetable_has_key(pt: PageTableU, va: VAddr) -> bool {
    ||| pt.mapping_4k.dom().contains(va) ||| pt.mapping_2m.dom().contains(va) ||| pt.mapping_1g.dom().contains(va)
    ||| pt.pagetable_window_locks.dom().contains(WindowVa { va })
}

/// Hiding a root entry of process `prc_ptr`'s page table drops from that table every 4K, 2M and 1G mapping and every window
/// lock under the lowest L4 index that still keys an entry and keeps everything else: every dropped key shares one L4 index,
/// every key with that index is dropped, and no key of the table has a lower L4 index.
#[verifier::opaque]
pub open spec fn process_pagetable_lowest_l4_hidden(old_u: KernelU, new_u: KernelU, prc_ptr: RwLockProcessPtr) -> bool {
    let process = old_u.process_map.spec_index(prc_ptr);
    let old_pagetable = process.pagetable->Some_0;
    let new_pagetable = new_u.process_map.spec_index(prc_ptr).pagetable->Some_0;
    &&& process.pagetable is Some
    &&& new_pagetable.mapping_4k.dom().subset_of(old_pagetable.mapping_4k.dom()) && new_pagetable.mapping_2m.dom().subset_of(old_pagetable.mapping_2m.dom()) && new_pagetable.mapping_1g.dom().subset_of(old_pagetable.mapping_1g.dom())
    &&& new_pagetable.pagetable_window_locks.dom().subset_of(old_pagetable.pagetable_window_locks.dom())
    &&& forall|va: VAddr, other_va: VAddr| #![trigger pagetable_key_dropped(old_pagetable, new_pagetable, va), pagetable_key_dropped(old_pagetable, new_pagetable, other_va)]
        pagetable_key_dropped(old_pagetable, new_pagetable, va) && pagetable_key_dropped(old_pagetable, new_pagetable, other_va) ==> spec_v2l4index(va) == spec_v2l4index(other_va)
    &&& forall|va: VAddr, other_va: VAddr| #![trigger pagetable_key_dropped(old_pagetable, new_pagetable, va), spec_v2l4index(other_va)]
        pagetable_key_dropped(old_pagetable, new_pagetable, va) && spec_v2l4index(other_va) == spec_v2l4index(va)
            ==> !new_pagetable.mapping_4k.dom().contains(other_va) && !new_pagetable.mapping_2m.dom().contains(other_va) && !new_pagetable.mapping_1g.dom().contains(other_va) && !new_pagetable.pagetable_window_locks.dom().contains(WindowVa { va: other_va })
    &&& forall|va: VAddr, other_va: VAddr| #![trigger pagetable_key_dropped(old_pagetable, new_pagetable, va), pagetable_has_key(old_pagetable, other_va)]
        pagetable_key_dropped(old_pagetable, new_pagetable, va) && pagetable_has_key(old_pagetable, other_va) ==> spec_v2l4index(va) <= spec_v2l4index(other_va)
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU {
            pagetable: Some(PageTableU {
                mapping_4k: old_pagetable.mapping_4k.restrict(new_pagetable.mapping_4k.dom()), mapping_2m: old_pagetable.mapping_2m.restrict(new_pagetable.mapping_2m.dom()), mapping_1g: old_pagetable.mapping_1g.restrict(new_pagetable.mapping_1g.dom()),
                pagetable_window_locks: old_pagetable.pagetable_window_locks.restrict(new_pagetable.pagetable_window_locks.dom()), ..old_pagetable
            }),
            ..process
        }),
        ..old_u
    })
}

/// `pt` maps nothing at 4K, 2M or 1G and holds no window lock.
pub open spec fn pagetable_emptied(pt: PageTableU) -> bool {
    &&& pt.mapping_4k == Map::<VAddr, MapEntry>::empty() && pt.mapping_2m == Map::<VAddr, MapEntry>::empty() && pt.mapping_1g == Map::<VAddr, MapEntry>::empty()
    &&& pt.pagetable_window_locks == Map::<WindowVa, LockStateU>::empty()
}

/// No IOVA has a 4K mapping in `iommu_table`.
pub open spec fn iommu_table_4k_empty(iommu_table: PageTableU) -> bool {
    forall|iova: VAddr| #![trigger iommu_table.mapping_4k.dom().contains(iova)] !iommu_table.mapping_4k.dom().contains(iova)
}

/// The attached flags of `iommu_root_table` after every function in `functions` is detached.
pub open spec fn pci_attached_after_detach(iommu_root_table: IommuRootTableU, functions: Set<PciBdf>) -> PerBdf<bool> {
    Seq::new(PCI_BUS_COUNT as nat, |bus: int| Seq::new(PCI_DEVICE_COUNT as nat, |device: int| Seq::new(PCI_FUNCTION_COUNT as nat,
        |function: int| iommu_root_table.attached.spec_index(bus).spec_index(device).spec_index(function) && !functions.contains((bus as usize, device as usize, function as usize)))))
}

/// Process `prc_ptr` gives up its PCI functions under lock holder `thread_id`: a process with an IOMMU table write-locks it, every
/// function of its page table's array is detached, the table drops its DID, and the IOTLB domain of that DID, if any, is
/// emptied; then every function of the array becomes unowned and the array is emptied.
pub open spec fn process_pci_functions_released(old_u: KernelU, new_u: KernelU, prc_ptr: RwLockProcessPtr, thread_id: LockThreadId) -> bool {
    let process = old_u.process_map.spec_index(prc_ptr);
    let pagetable = process.pagetable->Some_0;
    let functions = pagetable.pci_functions.dom();
    let iommu_root_table = old_u.iommu_root_table;
    new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU {
            pagetable: Some(PageTableU { pci_functions: Map::empty(), ..pagetable }),
            iommu_table: match process.iommu_table { Some(iommu_table) => Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: thread_id }, did: None, ..iommu_table }), None => None },
            ..process
        }),
        iommu_root_table: IommuRootTableU {
            owners: if functions == Set::<PciBdf>::empty() { iommu_root_table.owners } else { pci_owners_after_release(iommu_root_table.owners, functions) },
            attached: if process.iommu_table is Some { pci_attached_after_detach(iommu_root_table, functions) } else { iommu_root_table.attached },
        },
        iommu_tlb: if process.iommu_table is Some && process.iommu_table->Some_0.did is Some {
            old_u.iommu_tlb.insert(process.iommu_table->Some_0.did->Some_0, SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { old_u.iommu_tlb },
        ..old_u
    })
}

/// Exactly one 4K mapping leaves the write-locked IOMMU table of process `prc_ptr` and every other entry stays; it is the
/// least mapped IOVA.
pub open spec fn process_iommu_leaf_removed(old_u: KernelU, new_u: KernelU, prc_ptr: RwLockProcessPtr) -> bool {
    let process = old_u.process_map.spec_index(prc_ptr);
    let iommu_table = process.iommu_table->Some_0;
    let kept = new_u.process_map.spec_index(prc_ptr).iommu_table->Some_0.mapping_4k.dom();
    let removed = iommu_table.mapping_4k.dom().difference(kept);
    &&& process.iommu_table is Some
    &&& iommu_table.lock_state is WriteLocked
    &&& kept.subset_of(iommu_table.mapping_4k.dom())
    &&& removed.len() == 1
    &&& forall|iova: VAddr, other_iova: VAddr| #![trigger removed.contains(iova), iommu_table.mapping_4k.dom().contains(other_iova)]
        removed.contains(iova) && iommu_table.mapping_4k.dom().contains(other_iova) ==> iova <= other_iova
    &&& new_u == (KernelU {
        process_map: old_u.process_map.insert(prc_ptr, ProcessU { iommu_table: Some(PageTableU { mapping_4k: iommu_table.mapping_4k.restrict(kept), ..iommu_table }), ..process }),
        ..old_u
    })
}

/// At most this many steps of a kill or an exit work on the tables of one process: 512 * 512 * 512 * 513 = 68,853,694,464
/// IOMMU cursor positions plus 10,000 for locking the tables, the hidden root entries, the TLB flushes, the refunds, the
/// quota and unlock steps, and for a kill the zombie, retire, and walk steps.
pub open spec fn process_tables_step_bound() -> nat { 68_853_704_464 }
} // verus!
