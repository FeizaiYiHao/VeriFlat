use vstd::prelude::*;
use crate::*;

verus! {
/// EOF summary of kill_refund_direct_quota: `amount` of `size` quota moves from the thread's direct pending refund to its process; nothing else changes.
#[verifier::opaque]
pub(crate) open spec fn kill_refund_direct_quota_eof_transition_framing(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    size: PageSize, amount: usize) -> bool {
    let process = pre.prc_mp.spec_index(prc_ptr);
    let thread = pre.thrd_mp.spec_index(thrd_ptr);
    let new_process = post.prc_mp.spec_index(prc_ptr);
    let new_thread = post.thrd_mp.spec_index(thrd_ptr);
    &&& post == (KernelK { prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..pre })
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr)
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& new_process.view() == match size {
        PageSize::SZ4k => Process { quota_4k: (process.view().quota_4k + amount) as usize, ..process.view() },
        PageSize::SZ2m => Process { quota_2m: (process.view().quota_2m + amount) as usize, ..process.view() },
        PageSize::SZ1g => Process { quota_1g: (process.view().quota_1g + amount) as usize, ..process.view() },
    }
    &&& new_thread.view() == match size {
        PageSize::SZ4k => Thread { direct_free_quota_pending_4k: Ghost(0usize), ..thread.view() },
        PageSize::SZ2m => Thread { direct_free_quota_pending_2m: Ghost(0usize), ..thread.view() },
        PageSize::SZ1g => Thread { direct_free_quota_pending_1g: Ghost(0usize), ..thread.view() },
    }
    &&& new_process.view_lock() == process.view_lock()
    &&& new_process.control() == process.control()
    &&& new_process.is_init()
    &&& new_process.view_rodata() == process.view_rodata()
    &&& new_process.view_ghost() == process.view_ghost()
    &&& new_process.locking_thread() == process.locking_thread()
    &&& new_process.being_killed() == process.being_killed()
    &&& new_process.killer_info() == process.killer_info()
    &&& new_thread.view_lock() == thread.view_lock()
    &&& new_thread.control() == thread.control()
    &&& new_thread.is_init()
    &&& new_thread.view_rodata() == thread.view_rodata()
    &&& new_thread.view_ghost() == thread.view_ghost()
    &&& new_thread.locking_thread() == thread.locking_thread()
    &&& new_thread.being_killed() == thread.being_killed()
    &&& new_thread.killer_info() == thread.killer_info()
}

/// EOF closure of kill_refund_direct_quota: the invariant holds after its summary.
pub(crate) proof fn kill_refund_direct_quota_eof(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, size: PageSize, amount: usize)
    requires
        pre.inv(),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        !thread_is_dangling(pre.thrd_mp.spec_index(thrd_ptr)),
        pre.prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        match size {
            PageSize::SZ4k => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
            PageSize::SZ2m => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view(),
            PageSize::SZ1g => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g.view(),
        },
        match size {
            PageSize::SZ4k => pre.prc_mp.spec_index(prc_ptr).view().quota_4k + amount <= usize::MAX,
            PageSize::SZ2m => pre.prc_mp.spec_index(prc_ptr).view().quota_2m + amount <= usize::MAX,
            PageSize::SZ1g => pre.prc_mp.spec_index(prc_ptr).view().quota_1g + amount <= usize::MAX,
        },
        kill_refund_direct_quota_eof_transition_framing(pre, post, prc_ptr, thrd_ptr, size, amount),
        post.prc_mp.perms_wf(),
        thread_objects_wf(post.thrd_mp),
    ensures post.inv(),
{
    reveal(kill_refund_direct_quota_eof_transition_framing);
    assert(post.subsystems_inv()) by {
        reveal(process_objects_wf);
        reveal(thread_objects_wf); reveal(thread_temp_alloc_empty_unless_wlocked); reveal(thread_reserved_pcid_none_unless_wlocked);
        reveal(thread_syscall_progress_only_when_wlocked); reveal(thread_exited_only_when_wlocked); reveal(thread_free_quota_pending_empty_unless_wlocked); reveal(thread_ipc_transit_wf);
    };
    kill_refund_direct_quota_eof_memory(pre, post, prc_ptr, thrd_ptr, size, amount);
    kill_refund_direct_quota_eof_process(pre, post, prc_ptr, thrd_ptr, size, amount);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { cpu_dirty_map_wf_preserved_for_process_fields_except_quota(); };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { process_iommu_root_table_wf_preserved_for_process_fields_except_quota(); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { pci_function_ownership_wf_preserved_for_process_fields_except_quota(); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { iommu_tlb_wf_spec_preserved_for_process_fields_except_quota(); };
}

/// `kill_refund_direct_quota_eof` for the memory-management invariant.
proof fn kill_refund_direct_quota_eof_memory(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, size: PageSize, amount: usize)
    requires
        pre.inv(),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        !thread_is_dangling(pre.thrd_mp.spec_index(thrd_ptr)),
        pre.prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        match size {
            PageSize::SZ4k => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
            PageSize::SZ2m => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view(),
            PageSize::SZ1g => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g.view(),
        },
        match size {
            PageSize::SZ4k => pre.prc_mp.spec_index(prc_ptr).view().quota_4k + amount <= usize::MAX,
            PageSize::SZ2m => pre.prc_mp.spec_index(prc_ptr).view().quota_2m + amount <= usize::MAX,
            PageSize::SZ1g => pre.prc_mp.spec_index(prc_ptr).view().quota_1g + amount <= usize::MAX,
        },
        kill_refund_direct_quota_eof_transition_framing(pre, post, prc_ptr, thrd_ptr, size, amount),
        post.prc_mp.perms_wf(),
        thread_objects_wf(post.thrd_mp),
    ensures post.memory_management_inv(),
{
    reveal(kill_refund_direct_quota_eof_transition_framing);
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { container_process_page_pagetable_wf_preserved_for_process_fields_except_quota(); };
    assert(page_mappings_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { page_mappings_iommu_table_wf_preserved_for_process_fields_except_quota(); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { process_domain_unchanged_implies_process_pages_wf_preserved_forall(); };
    assert(process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr)) by { process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { broadcast use thread_staged_pages_wf_page_at; reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
    assert(thread_staged_pages_wf(post.thrd_mp, post.pg_arr)) by {
        thread_staged_4k_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
        thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr);
    };
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { process_pagetable_fields_unchanged_implies_process_pagetable_wf_preserved_forall(); };
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { process_iommu_table_fields_unchanged_implies_process_iommu_table_wf_preserved_forall(); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); };
    assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by { reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied); reveal(process_pagetable_wf); };
    kill_refund_direct_quota_eof_quotas(pre, post, prc_ptr, thrd_ptr, size, amount);
}

/// `kill_refund_direct_quota_eof` for the container quota sums of the three page sizes.
proof fn kill_refund_direct_quota_eof_quotas(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, size: PageSize, amount: usize)
    requires
        pre.inv(),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        !thread_is_dangling(pre.thrd_mp.spec_index(thrd_ptr)),
        pre.prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        match size {
            PageSize::SZ4k => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
            PageSize::SZ2m => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view(),
            PageSize::SZ1g => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g.view(),
        },
        match size {
            PageSize::SZ4k => pre.prc_mp.spec_index(prc_ptr).view().quota_4k + amount <= usize::MAX,
            PageSize::SZ2m => pre.prc_mp.spec_index(prc_ptr).view().quota_2m + amount <= usize::MAX,
            PageSize::SZ1g => pre.prc_mp.spec_index(prc_ptr).view().quota_1g + amount <= usize::MAX,
        },
        kill_refund_direct_quota_eof_transition_framing(pre, post, prc_ptr, thrd_ptr, size, amount),
        post.prc_mp.perms_wf(),
        thread_objects_wf(post.thrd_mp),
    ensures
        container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp),
        container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp),
        container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp),
{
    reveal(kill_refund_direct_quota_eof_transition_framing);
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp)) by {
        reveal(container_allocator_quota_sum_4k_wf); reveal(container_process_wf); reveal(container_thread_wf); reveal(process_thread_wf);
        one_member_changed_implies_process_effective_quota_4k_fold_sum_changed_by_forall(prc_ptr, if size == PageSize::SZ4k { amount as int } else { 0int });
        unchanged_members_implies_process_effective_quota_4k_fold_sum_eq_forall();
        unchanged_members_implies_thread_effective_quota_4k_fold_sum_eq_forall();
        one_member_changed_implies_thread_pending_4k_fold_sums_changed_by_forall(thrd_ptr, if size == PageSize::SZ4k { -(amount as int) } else { 0int }, pre.thrd_mp.spec_index(thrd_ptr).view().ctn_depth as int, 0int);
    };
    assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp)) by {
        reveal(container_allocator_quota_sum_2m_wf); reveal(container_process_wf); reveal(container_thread_wf); reveal(process_thread_wf);
        one_member_changed_implies_process_effective_quota_2m_fold_sum_changed_by_forall(prc_ptr, if size == PageSize::SZ2m { amount as int } else { 0int });
        unchanged_members_implies_process_effective_quota_2m_fold_sum_eq_forall();
        unchanged_members_implies_thread_effective_quota_2m_fold_sum_eq_forall();
        thread_pending_2m_change_at_one_thread_implies_folds_change_by(thrd_ptr, if size == PageSize::SZ2m { -(amount as int) } else { 0int }, pre.thrd_mp.spec_index(thrd_ptr).view().ctn_depth as int, 0int);
    };
    assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp)) by {
        reveal(container_allocator_quota_sum_1g_wf); reveal(container_process_wf); reveal(container_thread_wf); reveal(process_thread_wf);
        one_member_changed_implies_process_effective_quota_1g_fold_sum_changed_by_forall(prc_ptr, if size == PageSize::SZ1g { amount as int } else { 0int });
        unchanged_members_implies_process_effective_quota_1g_fold_sum_eq_forall();
        unchanged_members_implies_thread_effective_quota_1g_fold_sum_eq_forall();
        thread_pending_1g_change_at_one_thread_implies_folds_change_by(thrd_ptr, if size == PageSize::SZ1g { -(amount as int) } else { 0int }, pre.thrd_mp.spec_index(thrd_ptr).view().ctn_depth as int, 0int);
    };
}

/// `kill_refund_direct_quota_eof` for the process-management invariant.
proof fn kill_refund_direct_quota_eof_process(pre: KernelK, post: KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, size: PageSize, amount: usize)
    requires
        pre.inv(),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        !thread_is_dangling(pre.thrd_mp.spec_index(thrd_ptr)),
        pre.prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        match size {
            PageSize::SZ4k => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
            PageSize::SZ2m => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view(),
            PageSize::SZ1g => amount == pre.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g.view(),
        },
        match size {
            PageSize::SZ4k => pre.prc_mp.spec_index(prc_ptr).view().quota_4k + amount <= usize::MAX,
            PageSize::SZ2m => pre.prc_mp.spec_index(prc_ptr).view().quota_2m + amount <= usize::MAX,
            PageSize::SZ1g => pre.prc_mp.spec_index(prc_ptr).view().quota_1g + amount <= usize::MAX,
        },
        kill_refund_direct_quota_eof_transition_framing(pre, post, prc_ptr, thrd_ptr, size, amount),
        post.prc_mp.perms_wf(),
        thread_objects_wf(post.thrd_mp),
    ensures post.process_management_inv(),
{
    reveal(kill_refund_direct_quota_eof_transition_framing);
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
    assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by { process_fields_except_quota_unchanged_implies_process_pcid_counter_wf_preserved(); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { process_rodata_unchanged_implies_container_process_wf_preserved_forall(); };
    assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { container_process_tree_wf_preserved_for_process_fields_except_quota(); };
    assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { process_pagetable_fields_unchanged_implies_process_cpu_wf_preserved_forall(); };
    assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(process_thread_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
    assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by { container_thread_endpoint_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.edp_mp); };
    assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by { thread_scheduler_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp); };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_thread_process_management_fields(post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
    assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { process_thread_wf_preserved_for_process_thread_link_eq(pre.prc_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp); };
    assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
}
}
