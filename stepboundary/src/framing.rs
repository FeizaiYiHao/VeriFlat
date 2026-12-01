//! Derive the existing boundary contract for the observer.
use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub proof fn other_threads_holdings_kept_implies_kernel_step_boundary_framing(
    pre: KernelK, post: KernelK, actor: LockThreadId, lctx: LocalContext,
)
    requires
        other_threads_holdings_kept(pre, post, actor),
        pre.inv(),
        post.inv(),
        typed_lock_maps_aligned(&pre, &lctx),
        lctx.thread_id() != actor,
    ensures kernel_step_boundary_framing(pre, post, lctx),
{
    assert(kernel_step_boundary_framing(pre, post, lctx)) by {
        reveal(other_threads_holdings_kept);
        assert({
            &&& held_containers_unchanged(pre.ctn_mp, post.ctn_mp, &lctx)
            &&& post.ctn_mp.typed_lock_map_aligned(lctx.container_lock_map(), lctx.thread_id())
            &&& (forall|ctn_ptr: RwLockContainerPtr|
                #![trigger lctx.container_lock_map().dom().contains(ctn_ptr)]
                lctx.container_lock_map().dom().contains(ctn_ptr) ==> {
                &&& post.ctn_mp.dom().contains(ctn_ptr)
                &&& post.ctn_mp.lock_id_by_key(ctn_ptr) == pre.ctn_mp.lock_id_by_key(ctn_ptr)
            })
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(container_perms_wf);
            reveal(LockedMap::typed_lock_map_aligned);
        };
        assert({
            &&& held_processes_unchanged(pre.prc_mp, post.prc_mp, &lctx)
            &&& post.prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id())
            &&& (forall|prc_ptr: RwLockProcessPtr|
                #![trigger lctx.process_lock_map().dom().contains(prc_ptr)]
                lctx.process_lock_map().dom().contains(prc_ptr) ==> {
                &&& post.prc_mp.dom().contains(prc_ptr)
                &&& post.prc_mp.lock_id_by_key(prc_ptr) == pre.prc_mp.lock_id_by_key(prc_ptr)
            })
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedMap::typed_lock_map_aligned);
            reveal(process_perms_wf);
        };
        assert({
            &&& held_threads_unchanged(pre.thrd_mp, post.thrd_mp, &lctx)
            &&& post.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id())
            &&& (forall|thrd_ptr: RwLockThreadPtr|
                #![trigger lctx.thread_lock_map().dom().contains(thrd_ptr)]
                lctx.thread_lock_map().dom().contains(thrd_ptr) ==> {
                &&& post.thrd_mp.dom().contains(thrd_ptr)
                &&& post.thrd_mp.lock_id_by_key(thrd_ptr) == pre.thrd_mp.lock_id_by_key(thrd_ptr)
            })
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedMap::typed_lock_map_aligned);
            reveal(thread_perms_wf);
        };
        assert({
            &&& held_pagetables_unchanged(pre.pt_mp, post.pt_mp, &lctx)
            &&& post.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id())
            &&& (forall|pagetable_ptr: RwLockPageTableRoot|
                #![trigger lctx.pagetable_lock_map().dom().contains(pagetable_ptr)]
                lctx.pagetable_lock_map().dom().contains(pagetable_ptr) ==> {
                &&& post.pt_mp.dom().contains(pagetable_ptr)
                &&& post.pt_mp.lock_id_by_key(pagetable_ptr) == pre.pt_mp.lock_id_by_key(pagetable_ptr)
            })
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedMap::typed_lock_map_aligned);
            reveal(pagetable_perms_wf);
        };
        assert({
            &&& held_endpoints_unchanged(pre.ep_mp, post.ep_mp, &lctx)
            &&& post.ep_mp.typed_lock_map_aligned(lctx.endpoint_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedMap::typed_lock_map_aligned);
        };
        assert({
            &&& held_pcid_allocators_unchanged(pre.pcid_allc_mp, post.pcid_allc_mp, &lctx)
            &&& post.pcid_allc_mp.typed_lock_map_aligned(lctx.pcid_allocator_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedMap::typed_lock_map_aligned);
        };
        assert({
            &&& held_cpu_sets_unchanged(pre.cpu_set_mp, post.cpu_set_mp, &lctx)
            &&& post.cpu_set_mp.typed_lock_map_aligned(lctx.cpu_set_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedMap::typed_lock_map_aligned);
            reveal(cpu_set_perms_wf);
        };
        assert({
            &&& held_iommu_tables_unchanged(pre.it_mp, post.it_mp, &lctx)
            &&& post.it_mp.typed_lock_map_aligned(lctx.iommu_table_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedMap::typed_lock_map_aligned);
        };
        assert({
            &&& held_schedulers_unchanged(pre.sched_mp, post.sched_mp, &lctx)
            &&& post.sched_mp.typed_shard_lock_map_aligned(lctx.scheduler_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(UnLockedMap::typed_shard_lock_map_aligned);
            reveal(LockedArray::typed_lock_map_aligned);
        };
        assert({
            &&& held_pages_unchanged(pre.pg_arr, post.pg_arr, &lctx)
            &&& post.pg_arr.typed_lock_map_aligned(lctx.page_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedArray::typed_lock_map_aligned);
        };
        assert({
            &&& held_iommu_root_table_unchanged(pre.irt, post.irt, &lctx)
            &&& iommu_root_table_typed_lock_map_aligned(post.irt, lctx.iommu_root_table_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(iommu_root_table_typed_lock_map_aligned);
            assert({
                    let at = holder_lock_tokens(pre.irt.locking_thread(), lctx.thread_id());
                    &&& holder_lock_tokens(post.irt.locking_thread(), lctx.thread_id()) == at
                    &&& at != (None, None) ==> post.irt == pre.irt
            }) by { reveal(other_threads_holdings_kept); };
        };
        assert(post.cpu_offline_mp.typed_flag_lock_map_aligned(lctx.cpu_offline_flag_lock_map(), lctx.thread_id())) by {
            reveal(other_threads_holdings_kept);
            reveal(UnLockedMap::typed_flag_lock_map_aligned);
        };
        assert(held_owner_rodata_unchanged(pre, post, lctx)) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedMap::typed_lock_map_aligned);
            reveal(LockedArray::typed_lock_map_aligned);
        };
        assert({
            &&& held_pagetable_windows_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view(), &lctx)
            &&& pagetable_window_typed_lock_map_aligned(post.pt_mp, post.pt_lower.view(), lctx.pagetable_window_lock_map(), lctx.pagetable_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(pagetable_window_typed_lock_map_aligned);
            broadcast use spec_va_2m_valid_index_roundtrip;
            broadcast use spec_index2va_2m_valid;
        };
        assert({
            &&& post.pcid_needflush.typed_lock_map_aligned(lctx.pcid_needflush_lock_map(), lctx.thread_id())
            &&& (forall|cpu_id: CpuId, pcid: Pcid|
                #![trigger lctx.pcid_needflush_lock_map().dom().contains((cpu_id, pcid))]
                lctx.pcid_needflush_lock_map().dom().contains((cpu_id, pcid)) ==> {
                &&& post.pcid_needflush.spec_index(cpu_id, pcid).view_lock() == pre.pcid_needflush.spec_index(cpu_id, pcid).view_lock()
                &&& post.pcid_needflush.spec_index(cpu_id, pcid).is_init() == pre.pcid_needflush.spec_index(cpu_id, pcid).is_init()
                &&& post.pcid_needflush.spec_index(cpu_id, pcid).view() == pre.pcid_needflush.spec_index(cpu_id, pcid).view()
                &&& post.pcid_needflush.spec_index(cpu_id, pcid).view_rodata() == pre.pcid_needflush.spec_index(cpu_id, pcid).view_rodata()
                &&& post.pcid_needflush.spec_index(cpu_id, pcid).locking_thread() == pre.pcid_needflush.spec_index(cpu_id, pcid).locking_thread()
                &&& post.pcid_needflush.spec_index(cpu_id, pcid).control() == pre.pcid_needflush.spec_index(cpu_id, pcid).control()
            })
            &&& (forall|cpu_id: CpuId, pcid: Pcid|
                #![trigger typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write)]
                typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write)
                ==> post.pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == Some(lctx.cpu_id()))
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedArray2D::typed_lock_map_aligned);
        };
        assert(index_valid(NUM_CPUS, lctx.cpu_id()) ==> {
                    let own = lctx.cpu_id() as int;
                    &&& pre.cpu_op.view().view()[own] is InStep ==> post.cpu_hw_cr3_pcid[own].view() == pre.cpu_hw_cr3_pcid[own].view()
                    &&& post.cpu_op.view().view()[own] == pre.cpu_op.view().view()[own] || post.cpu_op.view().view()[own] is Idle
                    &&& pre.cpu_op.view().view()[own] is InStep ==> {
                        &&& post.cpu_trap_frame.view().view().dom().contains(lctx.cpu_id()) == pre.cpu_trap_frame.view().view().dom().contains(lctx.cpu_id())
                        &&& pre.cpu_trap_frame.view().view().dom().contains(lctx.cpu_id()) ==> post.cpu_trap_frame.view().view()[lctx.cpu_id()] == pre.cpu_trap_frame.view().view()[lctx.cpu_id()]
                    }
                }) by {
            reveal(other_threads_holdings_kept);
        };
        assert({
            &&& held_cpus_unchanged(pre.cpu_arr, post.cpu_arr, &lctx)
            &&& post.cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id())
            &&& (forall|cpu_id: CpuId|
                #![trigger typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write)]
                typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write)
                ==> post.cpu_arr.spec_index(cpu_id).view().view_ghost() == Some(lctx.cpu_id()))
            &&& (forall|cpu_id: CpuId|
                #![trigger lctx.cpu_lock_map().dom().contains(cpu_id)]
                lctx.cpu_lock_map().dom().contains(cpu_id) ==> {
                let op = post.cpu_op.view().view()[cpu_id as int];
                if cpu_id != lctx.cpu_id() && pre.cpu_arr.spec_index(cpu_id).view().view().view().state is Running {
                    op is User || op is Trap || (op is Idle && pre.cpu_arr.spec_index(cpu_id).view().being_killed())
                } else {
                    op == pre.cpu_op.view().view()[cpu_id as int]
                }
            })
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedArray::typed_lock_map_aligned);
            reveal(other_threads_holdings_kept);
            reveal(cpu_op_wf);
            reveal(thread_cpu_wf);
        };
        assert({
            &&& held_allocator_objects_unchanged(pre.allc_4k_mp, post.allc_4k_mp, &lctx, PageSize::SZ4k)
            &&& post.allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id())
            &&& post.allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id())
            &&& post.allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(UnLockedMap::typed_quota_lock_map_aligned);
            reveal(UnLockedMap::typed_cache_lock_map_aligned);
            reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
        };
        assert({
            &&& held_allocator_objects_unchanged(pre.allc_2m_mp, post.allc_2m_mp, &lctx, PageSize::SZ2m)
            &&& post.allc_2m_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_2m_lock_map(), lctx.thread_id())
            &&& post.allc_2m_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_2m_lock_map(), lctx.thread_id())
            &&& post.allc_2m_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_2m_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(UnLockedMap::typed_quota_lock_map_aligned);
            reveal(UnLockedMap::typed_cache_lock_map_aligned);
            reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
        };
        assert({
            &&& held_allocator_objects_unchanged(pre.allc_1g_mp, post.allc_1g_mp, &lctx, PageSize::SZ1g)
            &&& post.allc_1g_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_1g_lock_map(), lctx.thread_id())
            &&& post.allc_1g_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_1g_lock_map(), lctx.thread_id())
            &&& post.allc_1g_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_1g_lock_map(), lctx.thread_id())
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(UnLockedMap::typed_quota_lock_map_aligned);
            reveal(UnLockedMap::typed_cache_lock_map_aligned);
            reveal(UnLockedMap::typed_global_pool_lock_map_aligned);
        };
        assert({
            &&& (forall|it: RwLockPageTableRoot| #![trigger lctx.iommu_table_lock_map().dom().contains(it)]
                typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), it, TypedLockMode::Write) && iommu_table_tlb_entries_present(pre.iommu_tlb, pre.irt.view(), pre.it_mp, it)
                ==> iommu_table_tlb_entries_present(post.iommu_tlb, post.irt.view(), post.it_mp, it))
        }) by {
            reveal(other_threads_holdings_kept);
            reveal(LockedMap::typed_lock_map_aligned);
        };
    };
}
}
