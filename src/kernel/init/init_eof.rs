use vstd::prelude::*;

verus! {
use crate::*;
use super::*;
use super::boot_eof_pages::*;

pub(super) proof fn boot_subsystems_inv_eof(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        krnl.subsystems_inv(),
{
    assert(default_pagetable_wf(krnl.dflt_pt.view())) by { reveal(default_pagetable_wf); };
    assert(pagetable_objects_wf(krnl.pt_mp)) by { reveal(pagetable_objects_wf); };
    assert(pagetable_lower_wf(krnl.pt_mp, krnl.pt_lower.view())) by { reveal(pagetable_lower_wf); };
    assert(pagetable_window_holders_hold_pagetable(krnl.pt_mp, krnl.pt_lower.view())) by {
        reveal(pagetable_window_holders_hold_pagetable); reveal(WholePageTable::wf_window_locks); reveal(WholePageTable::l3_links_l2_wf); reveal(PageTableHigher::wf_l4);
    };
    assert(pagetable_hidden_leaves_only_when_locked(krnl.pt_mp, krnl.pt_lower.view())) by { reveal(pagetable_hidden_leaves_only_when_locked); };
    assert(pagetable_hidden_l1_only_when_locked(krnl.pt_mp, krnl.pt_lower.view())) by { reveal(pagetable_hidden_l1_only_when_locked); };
    assert(pagetable_window_stale_cpus_only_when_locked(krnl.pt_mp, krnl.pt_lower.view())) by { reveal(pagetable_window_stale_cpus_only_when_locked); };
    assert(pagetable_table_stale_cpus_only_when_wlocked(krnl.pt_mp)) by { reveal(pagetable_table_stale_cpus_only_when_wlocked); };
    assert(iommu_table_objects_wf(krnl.it_mp)) by { reveal(iommu_table_objects_wf); reveal(iommu_table_hidden_leaves_only_when_wlocked); };
    assert(page_array_wf(krnl.pg_arr)) by { reveal(boot_page_array_ready); };
    assert(cpu_array_wf(krnl.cpu_arr, krnl.dflt_pt.view())) by { reveal(cpu_array_wf); };
    assert(cpu_hw_cr3_pcid_wf(krnl.cpu_hw_cr3_pcid, krnl.cpu_arr, krnl.pcid_needflush, krnl.cpu_op.view().view())) by { reveal(cpu_hw_cr3_pcid_wf); reveal(PageTable::table_pages_wf); };
    assert(cpu_offline_flags_wf(krnl.cpu_offline_mp, krnl.cpu_arr)) by { reveal(cpu_offline_flags_wf); };
    assert(cpu_op_wf(krnl.cpu_op.view().view(), krnl.cpu_arr)) by { reveal(cpu_op_wf); };
    assert(cpu_trap_frame_wf(krnl.cpu_trap_frame.view().view(), krnl.cpu_arr)) by { reveal(cpu_trap_frame_wf); };
    assert(cpu_fp_wf(krnl.cpu_fp.view().view(), krnl.cpu_arr)) by { reveal(cpu_fp_wf); };
    assert(container_objects_wf(krnl.ctn_mp)) by { reveal(container_objects_wf); assert(container_tree_fields_wf(krnl.ctn_mp)) by { reveal(container_tree_fields_wf); }; };
    assert(process_objects_wf(krnl.prc_mp)) by { reveal(process_objects_wf); };
    assert(thread_objects_wf(krnl.thrd_mp)) by {
        reveal(thread_objects_wf);
        assert(thread_free_quota_pending_empty_unless_wlocked(krnl.thrd_mp)) by { reveal(thread_free_quota_pending_empty_unless_wlocked); };
        assert(thread_temp_alloc_empty_unless_wlocked(krnl.thrd_mp)) by { reveal(thread_temp_alloc_empty_unless_wlocked); };
        assert(thread_reserved_pcid_none_unless_wlocked(krnl.thrd_mp)) by { reveal(thread_reserved_pcid_none_unless_wlocked); };
        assert(thread_syscall_progress_only_when_wlocked(krnl.thrd_mp)) by { reveal(thread_syscall_progress_only_when_wlocked); };
        assert(thread_exited_only_when_wlocked(krnl.thrd_mp)) by { reveal(thread_exited_only_when_wlocked); };
        assert(thread_ipc_transit_wf(krnl.thrd_mp)) by { reveal(thread_ipc_transit_wf); };
    };
    assert(scheduler_objects_wf(krnl.sched_mp)) by { reveal(scheduler_objects_wf); };
    assert(cpu_set_objects_wf(krnl.cpu_set_mp)) by { reveal(cpu_set_objects_wf); };
    assert(pcid_allocator_objects_wf(krnl.pcid_allc_mp)) by { reveal(pcid_allocator_objects_wf); };
    assert(pcid_counters_objects_wf(krnl.pcid_counters_mp)) by { reveal(pcid_counters_objects_wf); };
    assert(pcid_allocator_reservations_wf(krnl.pcid_allc_mp)) by { reveal(pcid_allocator_reservations_wf); };
    assert(endpoint_objects_wf(krnl.edp_mp)) by { reveal(endpoint_objects_wf); };
    assert(allocator_objects_wf(krnl.allc_4k_mp)) by { reveal(allocator_objects_wf); };
    assert(allocator_objects_wf(krnl.allc_2m_mp)) by { reveal(allocator_objects_wf); };
    assert(allocator_objects_wf(krnl.allc_1g_mp)) by { reveal(allocator_objects_wf); };
}

proof fn boot_memory_management_inv_eof_allocator_pages(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        allocator_pages_wf(krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, krnl.pg_arr),
{
    assert(allocator_pages_wf(krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, krnl.pg_arr)) by { reveal(allocator_4k_pages_wf); reveal(allocator_2m_pages_wf); reveal(allocator_1g_pages_wf); reveal(boot_page_array_ready); };
}

proof fn boot_memory_management_inv_eof_allocator_free_pages(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        allocator_free_page_ptrs_wf(krnl.allc_4k_mp),
        allocator_free_page_ptrs_wf(krnl.allc_2m_mp),
        allocator_free_page_ptrs_wf(krnl.allc_1g_mp),
{
    assert(boot_free_4k_pool_wf(page_array, layout, free_4k_pool) && boot_free_2m_pool_wf(page_array, layout, free_2m_pool) && boot_free_1g_pool_wf(page_array, layout, free_1g_pool)) by { reveal(boot_page_array_ready); };
    assert(allocator_free_page_ptrs_wf(krnl.allc_4k_mp) && allocator_free_page_ptrs_wf(krnl.allc_2m_mp) && allocator_free_page_ptrs_wf(krnl.allc_1g_mp)) by {
        assert(forall|p: PagePtr| #![trigger page_ptr_2m_valid(p)] p % 0x200000 == 0 ==> p % 0x1000 == 0) by (bit_vector);
        assert(forall|p: PagePtr| #![trigger page_ptr_1g_valid(p)] p % 0x40000000 == 0 ==> p % 0x1000 == 0) by (bit_vector);
        reveal(allocator_free_page_ptrs_wf);
    };
}

proof fn boot_memory_management_inv_eof_free_4k(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        allocator_4k_free_lists_wf(krnl.allc_4k_mp, krnl.pg_arr),
{
    assert(allocator_4k_free_lists_wf(krnl.allc_4k_mp, krnl.pg_arr)) by { reveal(allocator_4k_free_lists_wf); reveal(allocator_global_pool_4k_pages_wf); reveal(allocator_cpu_cache_4k_pages_wf); reveal(boot_page_array_ready); };
}

proof fn boot_memory_management_inv_eof_free_2m(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        allocator_2m_free_lists_wf(krnl.allc_2m_mp, krnl.pg_arr),
{
    assert(allocator_2m_free_lists_wf(krnl.allc_2m_mp, krnl.pg_arr)) by { reveal(allocator_2m_free_lists_wf); reveal(allocator_global_pool_2m_pages_wf); reveal(allocator_cpu_cache_2m_pages_wf); reveal(boot_page_array_ready); };
}

proof fn boot_memory_management_inv_eof_free_1g(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        allocator_1g_free_lists_wf(krnl.allc_1g_mp, krnl.pg_arr),
        allocator_1g_cpu_caches_empty_wf(krnl.allc_1g_mp),
{
    assert(allocator_1g_free_lists_wf(krnl.allc_1g_mp, krnl.pg_arr)) by { reveal(allocator_1g_free_lists_wf); reveal(allocator_global_pool_1g_pages_wf); reveal(allocator_cpu_cache_1g_pages_wf); reveal(boot_page_array_ready); };
    assert(allocator_1g_cpu_caches_empty_wf(krnl.allc_1g_mp)) by { reveal(allocator_1g_cpu_caches_empty_wf); };
}

proof fn boot_memory_management_inv_eof_object_pages(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        container_pages_wf(krnl.ctn_mp, krnl.pg_arr),
        process_pages_wf(krnl.prc_mp, krnl.pg_arr),
        pagetable_pages_wf(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr),
        thread_pages_wf(krnl.thrd_mp, krnl.pg_arr),
        scheduler_pages_wf(krnl.sched_mp, krnl.pg_arr),
        cpu_set_pages_wf(krnl.cpu_set_mp, krnl.pg_arr),
        pcid_allocator_pages_wf(krnl.pcid_allc_mp, krnl.pg_arr),
        thread_staged_pages_wf(krnl.thrd_mp, krnl.pg_arr),
        endpoint_pages_wf(krnl.edp_mp, krnl.pg_arr),
{
    boot_memory_management_inv_eof_container_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_process_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_pagetable_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_thread_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_scheduler_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_cpu_set_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_pcid_allocator_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_thread_staged_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_endpoint_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
}

proof fn boot_memory_management_inv_eof_mappings(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        hugepage_2m_wf(krnl.pg_arr),
        hugepage_1g_wf(krnl.pg_arr),
        page_mappings_pagetable_wf(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr),
        container_process_page_pagetable_wf(krnl.ctn_mp, krnl.prc_mp, krnl.pt_mp, krnl.pg_arr),
        page_mappings_iommu_table_wf(krnl.it_mp, krnl.pg_arr),
        container_process_page_iommu_table_wf(krnl.ctn_mp, krnl.prc_mp, krnl.it_mp, krnl.pg_arr),
{
    assert(hugepage_2m_wf(krnl.pg_arr)) by { reveal(boot_page_array_ready); };
    assert(hugepage_1g_wf(krnl.pg_arr)) by { reveal(boot_page_array_ready); };
    assert(page_mappings_pagetable_wf(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr)) by {
        reveal(mapped_4k_page_pagetable_wf); reveal(mapped_2m_page_pagetable_wf); reveal(mapped_1g_page_pagetable_wf); reveal(boot_page_array_ready); reveal(WholePageTable::wf_mapping_4k);
        reveal(WholePageTable::wf_mapping_2m); reveal(PageTableHigher::wf_mapping_1g); reveal(PageTableHigher::wf_l4); reveal(WholePageTable::l3_links_l2_wf); reveal(WholePageTable::wf_l2); page_ptr_valid_implies_page_index_valid();
        broadcast use spec_va_4k_valid_index_roundtrip, WholePageTable::spec_resolve_mapping_4k_l1_some_implies_spec_nonempty_4k_l1_eq,
            WholePageTable::spec_resolve_mapping_2m_l2_some_implies_spec_nonempty_2m_l2_eq, PageTableHigher::spec_nonempty_l4_resolves_implies_spec_nonempty_1g_l3_eq_resolve;
    };
    assert(container_process_page_pagetable_wf(krnl.ctn_mp, krnl.prc_mp, krnl.pt_mp, krnl.pg_arr)) by { reveal(container_process_page_pagetable_wf); reveal(boot_page_array_ready); };
    assert(page_mappings_iommu_table_wf(krnl.it_mp, krnl.pg_arr) && container_process_page_iommu_table_wf(krnl.ctn_mp, krnl.prc_mp, krnl.it_mp, krnl.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(boot_page_array_ready); };
}

/// EOF closure of `finish_init_from_boot` for the IO leaves: the boot 4K manifest is the dom0 table's only mapping.
proof fn boot_memory_management_inv_eof_io_mappings(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        pagetable_pci_mappings_wf(krnl.pci_bars.view(), krnl.pt_mp, krnl.pt_lower.view()),
{
    assert(pagetable_pci_mappings_wf(krnl.pci_bars.view(), krnl.pt_mp, krnl.pt_lower.view())) by {
        reveal(pagetable_pci_mappings_wf); reveal(boot_page_array_ready); reveal(WholePageTable::wf_mapping_4k);
        reveal(WholePageTable::wf_mapping_2m); reveal(PageTableHigher::wf_mapping_1g); reveal(PageTableHigher::wf_l4); reveal(WholePageTable::l3_links_l2_wf); reveal(WholePageTable::wf_l2);
        broadcast use spec_va_4k_valid_index_roundtrip, WholePageTable::spec_resolve_mapping_4k_l1_some_implies_spec_nonempty_4k_l1_eq,
            WholePageTable::spec_resolve_mapping_2m_l2_some_implies_spec_nonempty_2m_l2_eq, PageTableHigher::spec_nonempty_l4_resolves_implies_spec_nonempty_1g_l3_eq_resolve;
    };
}

pub(super) proof fn boot_memory_management_inv_eof(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
        pci_bar_table_wf(krnl.pci_bars.view()),
        pci_bar_pages_unavailable_wf(krnl.pci_bars.view(), page_array),
    ensures
        krnl.memory_management_inv(),
{
    boot_memory_management_inv_eof_allocator_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_allocator_free_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_free_4k(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_free_2m(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_free_1g(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_object_pages(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_mappings(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_memory_management_inv_eof_io_mappings(
        krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable, cpu_page_closure,
        free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr,
    );
    boot_layout_implies_container_owned_pages_wf(krnl, layout, page_array, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages);
    boot_layout_implies_iommu_table_pages_wf(krnl, layout, page_array, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool);
    assert(process_pagetable_wf(krnl.prc_mp, krnl.pt_mp)) by { reveal(process_pagetable_wf); };
    assert(process_iommu_table_wf(krnl.prc_mp, krnl.it_mp)) by { reveal(process_iommu_table_wf); };
    assert(process_emptied_tables_wf(krnl.prc_mp, krnl.pt_mp, krnl.pt_lower.view(), krnl.it_mp, krnl.pg_arr)) by { reveal(process_emptied_tables_wf); };
    assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(krnl.pt_mp, krnl.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); };
    boot_layout_implies_process_object_pages_owner_wf(krnl, layout, page_array, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool);
    boot_layout_implies_page_object_owner_wf(krnl, layout, page_array, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool);
    boot_layout_implies_container_allocator_quota_sum_4k_wf(krnl, layout);
    boot_layout_implies_container_allocator_quota_sum_2m_wf(krnl, layout);
    boot_layout_implies_container_allocator_quota_sum_1g_wf(krnl, layout);
    assert(container_allocator_wf(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp)) by { reveal(container_allocator_wf); };
    assert(container_kill_retire_wf(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp)) by { reveal(container_kill_retire_wf); };
}

pub(super) proof fn boot_process_management_inv_eof(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
    ensures
        krnl.process_management_inv(),
{
    assert(cpu_own_container_write_owner_wf(krnl.ctn_mp, krnl.cpu_arr)) by { reveal(cpu_own_container_write_owner_wf); };
    assert(container_tree_wf(krnl.rt_ctn, krnl.ctn_mp)) by {
        reveal(container_root_wf);
        reveal(container_children_parent_wf);
        reveal(container_linkedlist_wf);
        reveal(container_uppertree_seq_parent_wf);
        reveal(container_subtree_set_wf);
        reveal(container_uppertree_seq_wf);
    };
    assert(container_process_wf(krnl.ctn_mp, krnl.prc_mp)) by { reveal(container_process_wf); };
    assert(container_process_tree_wf(krnl.ctn_mp, krnl.prc_mp)) by {
        reveal(process_root_wf);
        reveal(process_children_parent_wf);
        reveal(process_linkedlist_wf);
        reveal(process_uppertree_seq_parent_wf);
        reveal(process_subtree_set_wf);
        reveal(process_uppertree_seq_wf);
        reveal(container_process_tree_wf);
    };
    assert(process_kill_mark_wf(krnl.ctn_mp, krnl.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(krnl.ctn_mp, krnl.prc_mp)) by { reveal(container_kill_mark_wf); };
    assert(cpu_set_kill_mark_wf(krnl.ctn_mp, krnl.cpu_set_mp, krnl.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(process_state_lock_wf(krnl.prc_mp)) by { reveal(process_state_lock_wf); };
    assert(container_endpoint_wf(krnl.ctn_mp, krnl.edp_mp)) by { reveal(container_endpoint_wf); };
    assert(container_cpu_wf(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr)) by { reveal(container_cpu_wf); };
    assert(thread_endpoint_descriptors_wf(krnl.thrd_mp, krnl.edp_mp)) by { reveal(thread_endpoint_descriptors_wf); };
    assert(thread_endpoint_queue_wf(krnl.thrd_mp, krnl.edp_mp)) by { reveal(thread_endpoint_queue_wf); };
    assert(thread_caller_callee_wf(krnl.thrd_mp)) by { reveal(thread_caller_callee_wf); };
    assert(container_thread_endpoint_wf(krnl.ctn_mp, krnl.thrd_mp, krnl.edp_mp)) by { reveal(container_thread_endpoint_wf); };
    assert(container_scheduler_wf(krnl.ctn_mp, krnl.sched_mp)) by { reveal(container_scheduler_wf); };
    assert(container_cpu_set_wf(krnl.ctn_mp, krnl.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_offline_flags_wf(krnl.ctn_mp, krnl.cpu_offline_mp)) by { reveal(container_cpu_offline_flags_wf); };
    assert(container_pcid_allocator_wf(krnl.ctn_mp, krnl.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
    assert(pcid_allocator_pcid_counters_wf(krnl.pcid_allc_mp, krnl.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
    assert(pcid_free_stack_wf(krnl.pcid_allc_mp, krnl.pcid_counters_mp)) by { reveal(pcid_free_stack_wf); };
    assert(process_pcid_counter_wf(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_counters_mp)) by { reveal(process_pcid_counter_wf); };
    assert(thread_pcid_counter_reservation_wf(krnl.ctn_mp, krnl.thrd_mp, krnl.pcid_allc_mp, krnl.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    boot_layout_implies_thread_scheduler_wf(krnl, layout, scheduler_node_addr);
    assert(container_thread_wf(krnl.ctn_mp, krnl.thrd_mp)) by { reveal(container_thread_wf); };
    assert(process_cpu_wf(krnl.prc_mp, krnl.cpu_arr)) by { reveal(process_cpu_wf); };
    boot_layout_implies_process_thread_wf(krnl, layout, process_node_addr);
    assert(process_emptied_threads_wf(krnl.prc_mp, krnl.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(thread_cpu_wf(krnl.thrd_mp, krnl.cpu_arr)) by { reveal(thread_cpu_wf); };
    assert(thread_zombie_wf(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp)) by { reveal(thread_zombie_wf); };
}

pub(super) proof fn boot_kernel_inv_eof(
    krnl: &KernelK, layout: BootKernelLayout, kernel_l4_end: usize, initial_regs: Registers, kernel_entries: Seq<PageEntry>, manifest_4k: Map<VAddr, MapEntry>,
    page_array: PageLockedArray, pcid_needflush: PcidNeedFlushArray, cpu_hw_cr3_pcid: CpuHwCr3PcidArray, default_pagetable: ReadOnlyNode<PageTable>,
    cpu_page_closure: Set<PagePtr>, free_4k_pool: &LinkedList<PagePtr, 233>, free_2m_pool: &LinkedList<PagePtr, 233>,
    free_1g_pool: &LinkedList<PagePtr, 233>, owned_pages: Set<PagePtr>, scheduler_node_addr: usize,
    process_node_addr: usize,
)
    requires
        0 < NUM_CPUS,
        layout.pointers_wf(),
        irt_cell_base_spec() as int + VTD_TABLE_SIZE as int <= usize::MAX as int,
        layout.iommu_root_table_base() % VTD_TABLE_SIZE == 0,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= MEM_MASK as int,
        layout.iommu_root_table_base() as int + IOMMU_ROOT_TABLE_STATIC_SIZE as int <= usize::MAX as int,
        pei_valid(kernel_l4_end),
        kernel_entries.len() == kernel_l4_end,
        boot_dom0_manifest_wf(manifest_4k, layout.root_ctn),
        boot_page_array_ready(page_array, layout, cpu_page_closure, manifest_4k, free_4k_pool, free_2m_pool, free_1g_pool),
        forall|pg_ptr: PagePtr| #![trigger cpu_page_closure.contains(pg_ptr)] cpu_page_closure.contains(pg_ptr) ==> page_ptr_valid(pg_ptr),
        boot_default_pagetable_ready(default_pagetable, kernel_l4_end),
        boot_pcid_needflush_ready(pcid_needflush),
        boot_cpu_hw_cr3_pcid_ready(cpu_hw_cr3_pcid, default_pagetable.view().cr3),
        forall|pg_ptr: PagePtr| #![trigger owned_pages.contains(pg_ptr)] owned_pages.contains(pg_ptr) <==> page_ptr_valid(pg_ptr),
        boot_kernel_state(krnl, layout, kernel_l4_end, initial_regs, kernel_entries, manifest_4k, page_array, pcid_needflush, cpu_hw_cr3_pcid, default_pagetable,
            cpu_page_closure, free_4k_pool, free_2m_pool, free_1g_pool, owned_pages, scheduler_node_addr, process_node_addr),
        krnl.subsystems_inv(),
        krnl.memory_management_inv(),
        krnl.process_management_inv(),
    ensures
        krnl.inv(),
{
    assert(process_iommu_root_table_wf(krnl.irt.view(), krnl.prc_mp, krnl.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(krnl.irt.view(), krnl.prc_mp, krnl.pt_mp)) by { reveal(pci_function_ownership_wf); };
    assert(iommu_tlb_wf(krnl.iommu_tlb, krnl.irt.view(), krnl.prc_mp, krnl.it_mp)) by { reveal(iommu_tlb_wf); };
    assert(iommu_structure_cache_wf(krnl.iommu_tlb, krnl.irt.view(), krnl.it_mp)) by { reveal(iommu_structure_cache_wf); };
    assert(cpu_dirty_map_wf(krnl.ctn_mp, krnl.cpu_set_mp, krnl.prc_mp, krnl.cpu_arr, krnl.cpu_tlb, krnl.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container);
        reveal(cpu_dirty_map_process_pcid_match);
        reveal(cpu_dirty_map_covers_nonempty_caches);
    };
    assert(cpu_tlb_wf(krnl.cpu_tlb, krnl.pt_mp, krnl.pt_lower.view(), krnl.cpu_arr, krnl.pcid_needflush)) by { reveal(cpu_tlb_wf); };
    assert(cpu_structure_cache_wf(krnl.cpu_tlb, krnl.pt_mp, krnl.pt_lower.view(), krnl.cpu_arr, krnl.pcid_needflush)) by { reveal(cpu_structure_cache_wf); };
    assert(store_buffers_empty_in_step_or_off(krnl.cpu_op.view())) by { reveal(store_buffers_empty_in_step_or_off); };
    assert(cpu_interrupt_state_wf(krnl.cpu_op.view())) by { reveal(cpu_interrupt_state_wf); };
    assert(pending_stores_covered_by_tlb(krnl.cpu_op.view(), krnl.cpu_hw_cr3_pcid, krnl.cpu_tlb)) by { reveal(pending_stores_covered_by_tlb); };
    assert(pending_dma_covered_by_iotlb(krnl.iommu_tlb)) by { reveal(pending_dma_covered_by_iotlb); };
    // At boot only cpu 0 is not Off, and it is neither halted nor has a halt decided; every request bit is clear.
    assert(own_shard_empty_while_halting(krnl.cpu_op.view(), krnl.cpu_arr, krnl.sched_mp)) by { reveal(own_shard_empty_while_halting); };
    assert(offline_requests_clear_while_halting(krnl.cpu_op.view(), krnl.cpu_offline_mp)) by { reveal(offline_requests_clear_while_halting); };
}
}
