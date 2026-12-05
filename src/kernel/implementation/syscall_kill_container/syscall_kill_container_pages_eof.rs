use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_retire_eof_entry::kill_container_retire_eof_subtree_empty;

verus! {
/// The killer sets `retire_ready` on the marked container `ctn_ptr` and changes nothing else.
pub(crate) open spec fn kill_container_pages_eof_transition_framing(pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr) -> bool {
    &&& post == (KernelK { ctn_mp: post.ctn_mp, ..pre })
    &&& post.ctn_mp.perms_wf()
    &&& post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr)
    &&& post.ctn_mp.spec_index(ctn_ptr).view() == (Container { retire_ready: Ghost(true), ..pre.ctn_mp.spec_index(ctn_ptr).view() })
    &&& post.ctn_mp.spec_index(ctn_ptr).is_init() == pre.ctn_mp.spec_index(ctn_ptr).is_init()
    &&& post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata()
    &&& post.ctn_mp.spec_index(ctn_ptr).view_ghost() == pre.ctn_mp.spec_index(ctn_ptr).view_ghost()
    &&& post.ctn_mp.spec_index(ctn_ptr).locking_thread() == pre.ctn_mp.spec_index(ctn_ptr).locking_thread()
    &&& post.ctn_mp.spec_index(ctn_ptr).control() == pre.ctn_mp.spec_index(ctn_ptr).control()
}

/// The memory invariants hold after the killer sets `retire_ready` on the empty, drained container `ctn_ptr`.
proof fn kill_container_pages_eof_memory(pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        kill_container_pages_eof_transition_framing(pre, post, ctn_ptr),
        ({
            let target = pre.ctn_mp.spec_index(ctn_ptr);
            let ro = target.view_rodata().view();
            &&& target.being_killed()
            &&& target.view_ghost().owned_processes.view() == Set::<RwLockProcessPtr>::empty()
            &&& target.view_ghost().owned_threads.view() == Set::<RwLockThreadPtr>::empty()
            &&& target.view_ghost().owned_indirect_threads.view() == Set::<RwLockThreadPtr>::empty()
            &&& target.view().children.view().len() == 0
            &&& pre.allc_4k_mp.spec_index(ro.allocator_ptr_4k).quota.view().value == 0
            &&& pre.allc_2m_mp.spec_index(ro.allocator_ptr_2m).quota.view().value == 0
            &&& pre.allc_1g_mp.spec_index(ro.allocator_ptr_1g).quota.view().value == 0
            &&& forall|i: CpuId| #![trigger pre.allc_4k_mp.spec_index(ro.allocator_ptr_4k).cpu_caches.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> pre.allc_4k_mp.spec_index(ro.allocator_ptr_4k).cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
            &&& forall|i: CpuId| #![trigger pre.allc_2m_mp.spec_index(ro.allocator_ptr_2m).cpu_caches.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> pre.allc_2m_mp.spec_index(ro.allocator_ptr_2m).cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
            &&& forall|i: CpuId| #![trigger pre.allc_1g_mp.spec_index(ro.allocator_ptr_1g).cpu_caches.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> pre.allc_1g_mp.spec_index(ro.allocator_ptr_1g).cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
        }),
    ensures post.memory_management_inv(),
{
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, ctn_ptr);
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_iommu_table_wf); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { reveal(container_pages_wf); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { reveal(page_array_wf); reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
    assert(container_process_allocator_quota_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        reveal(container_process_allocator_quota_4k_wf); reveal(container_process_allocator_quota_2m_wf); reveal(container_process_allocator_quota_1g_wf);
    };
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_allocator_wf); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by {
        assert(pre.ctn_mp.spec_index(ctn_ptr).view_ghost().subtree_set.view() =~= Set::<RwLockContainerPtr>::empty()) by { broadcast use kill_container_retire_eof_subtree_empty; };
        reveal(container_kill_retire_wf);
    };
}

/// The process invariants hold after the killer sets `retire_ready` on the container `ctn_ptr`.
proof fn kill_container_pages_eof_process(pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        kill_container_pages_eof_transition_framing(pre, post, ctn_ptr),
    ensures post.process_management_inv(),
{
    container_kill_mark_wf_at(pre.ctn_mp, pre.prc_mp, ctn_ptr);
    assert(container_tree_wf(post.rt_ctn, post.ctn_mp)) by { container_no_change_to_tree_fields_implies_wf(pre.rt_ctn, pre.ctn_mp, post.ctn_mp); };
    assert(pre.ctn_mp.dom().contains(pre.rt_ctn)) by { reveal(container_root_wf); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); };
    assert(per_container_process_tree_wf(post.ctn_mp, post.prc_mp)) by { reveal(per_container_process_tree_wf); };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(container_endpoint_wf(post.ctn_mp, post.ep_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.ep_mp, post.ep_mp); };
    assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by { reveal(container_cpu_wf); };
    assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.ep_mp)) by {
        container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.ep_mp, post.ep_mp);
    };
    assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { reveal(container_scheduler_wf); };
    assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
    assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { reveal(container_cpu_offline_flags_wf); };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
    assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_cnt_mp)) by { reveal(process_pcid_counter_wf); };
    assert(container_thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by {
        container_thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp);
    };
    assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { reveal(container_thread_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); reveal(container_thread_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_cnt_mp)) by { reveal(thread_pcid_counter_reservation_wf); };
}

/// Closes `inv()` after the killer sets `retire_ready` on the marked container `ctn_ptr`, which is empty and whose
/// allocators hold no quota and no cached page: only that container's ghost flag changed.
pub(crate) proof fn kill_container_pages_eof_retire_ready(pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        kill_container_pages_eof_transition_framing(pre, post, ctn_ptr),
        ({
            let target = pre.ctn_mp.spec_index(ctn_ptr);
            let ro = target.view_rodata().view();
            &&& target.being_killed()
            &&& target.view_ghost().owned_processes.view() == Set::<RwLockProcessPtr>::empty()
            &&& target.view_ghost().owned_threads.view() == Set::<RwLockThreadPtr>::empty()
            &&& target.view_ghost().owned_indirect_threads.view() == Set::<RwLockThreadPtr>::empty()
            &&& target.view().children.view().len() == 0
            &&& pre.allc_4k_mp.spec_index(ro.allocator_ptr_4k).quota.view().value == 0
            &&& pre.allc_2m_mp.spec_index(ro.allocator_ptr_2m).quota.view().value == 0
            &&& pre.allc_1g_mp.spec_index(ro.allocator_ptr_1g).quota.view().value == 0
            &&& forall|i: CpuId| #![trigger pre.allc_4k_mp.spec_index(ro.allocator_ptr_4k).cpu_caches.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> pre.allc_4k_mp.spec_index(ro.allocator_ptr_4k).cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
            &&& forall|i: CpuId| #![trigger pre.allc_2m_mp.spec_index(ro.allocator_ptr_2m).cpu_caches.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> pre.allc_2m_mp.spec_index(ro.allocator_ptr_2m).cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
            &&& forall|i: CpuId| #![trigger pre.allc_1g_mp.spec_index(ro.allocator_ptr_1g).cpu_caches.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> pre.allc_1g_mp.spec_index(ro.allocator_ptr_1g).cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
        }),
    ensures
        post.inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post),
{
    assert(container_perms_wf(post.ctn_mp)) by { reveal(container_perms_wf); reveal(container_tree_fields_wf); };
    assert(post.subsystems_inv()) by { reveal(KernelK::default_pagetable_wf); };
    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&pre, &post)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
    assert(kernel_container_nonlock_fields_and_quotas_unchanged(&pre, &post)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
    kill_container_pages_eof_memory(pre, post, ctn_ptr); kill_container_pages_eof_process(pre, post, ctn_ptr);
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pt_mp, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(container_cpu_wf);
    };
}
} // verus!
