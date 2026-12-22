use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_sets_equal};
use crate::*;

verus! {
/// A section that write-holds one thread throughout, changes no non-lock field, and moves
/// lock modes only on pages and allocator objects leaves the complete projection unchanged.
pub proof fn kernel_thread_write_held_section_implies_u_eq(pre: &KernelK, post: &KernelK, pre_lctx: &LocalContext, post_lctx: &LocalContext, thrd_ptr: RwLockThreadPtr)
    requires
        post.inv(),
        post_lctx.cpu_id() == pre_lctx.cpu_id(),
        pre.thrd_mp.typed_lock_map_aligned(pre_lctx.thread_lock_map(), pre_lctx.thread_id()),
        post.thrd_mp.typed_lock_map_aligned(post_lctx.thread_lock_map(), post_lctx.thread_id()),
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(post_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        *post == (KernelK { pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, allc_4k_mp: post.allc_4k_mp, allc_2m_mp: post.allc_2m_mp, allc_1g_mp: post.allc_1g_mp, ..*pre }),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
    ensures
        kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{
    broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal;
    pre.thrd_mp.typed_lock_map_aligned_write_at(pre_lctx.thread_lock_map(), pre_lctx.thread_id(), thrd_ptr);
    post.thrd_mp.typed_lock_map_aligned_write_at(post_lctx.thread_lock_map(), post_lctx.thread_id(), thrd_ptr);
    kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(pre, post);
}

/// Unchanged non-lock fields and user-visible lock modes leave the complete projection unchanged.
pub proof fn kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(pre: &KernelK, post: &KernelK)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
        post.irt.view().owners() == pre.irt.view().owners(),
        post.irt.view().iommu_roots() == pre.irt.view().iommu_roots(),
        post.cpu_tlb.view() == pre.cpu_tlb.view(),
        post.iommu_tlb.view() == pre.iommu_tlb.view(),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            post.ctn_mp.dom().contains(p) && pre.ctn_mp.dom().contains(p) ==> {
                &&& post.ctn_mp.spec_index(p).lock_state_u() == pre.ctn_mp.spec_index(p).lock_state_u()
                &&& post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
            },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            post.prc_mp.dom().contains(p) && pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).lock_state_u() == pre.prc_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            post.pt_mp.dom().contains(p) && pre.pt_mp.dom().contains(p) ==> {
                &&& post.pt_mp.spec_index(p).lock_state_u() == pre.pt_mp.spec_index(p).lock_state_u()
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
            },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            post.it_mp.dom().contains(p) && pre.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).lock_state_u() == pre.it_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            post.thrd_mp.dom().contains(p) && pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).lock_state_u() == pre.thrd_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
            post.edp_mp.dom().contains(p) && pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).lock_state_u() == pre.edp_mp.spec_index(p).lock_state_u(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.lock_state_u() == pre.cpu_arr.spec_index(i).value.lock_state_u(),
    ensures
        kernel_k_to_kernel_u(*pre) == kernel_k_to_kernel_u(*post),
{ kernel_lock_states_unchanged_except_tables_of_implies_u_eq(pre, post, None); }

/// Unchanged non-lock fields and user-visible lock modes, except on the page table and IOMMU table of the zombie process
/// `zombie`, if any, which the projection hides, leave the complete projection unchanged.
pub proof fn kernel_lock_states_unchanged_except_tables_of_implies_u_eq(pre: &KernelK, post: &KernelK, zombie: Option<RwLockProcessPtr>)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        zombie is Some ==> post.prc_mp.dom().contains(zombie->Some_0),
        zombie is Some ==> post.prc_mp.spec_index(zombie->Some_0).view().zombie,
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
        post.irt.view().owners() == pre.irt.view().owners(),
        post.irt.view().iommu_roots() == pre.irt.view().iommu_roots(),
        post.cpu_tlb.view() == pre.cpu_tlb.view(),
        post.iommu_tlb.view() == pre.iommu_tlb.view(),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            post.ctn_mp.dom().contains(p) && pre.ctn_mp.dom().contains(p) ==> {
                &&& post.ctn_mp.spec_index(p).lock_state_u() == pre.ctn_mp.spec_index(p).lock_state_u()
                &&& post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
            },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            post.prc_mp.dom().contains(p) && pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).lock_state_u() == pre.prc_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            post.pt_mp.dom().contains(p) && pre.pt_mp.dom().contains(p) && (zombie is Some ==> p != post.prc_mp.spec_index(zombie->Some_0).view().pt_ptr) ==> {
                &&& post.pt_mp.spec_index(p).lock_state_u() == pre.pt_mp.spec_index(p).lock_state_u()
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
            },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            post.it_mp.dom().contains(p) && pre.it_mp.dom().contains(p) && (zombie is Some ==> Some(p) != post.prc_mp.spec_index(zombie->Some_0).view().it_ptr)
                ==> post.it_mp.spec_index(p).lock_state_u() == pre.it_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            post.thrd_mp.dom().contains(p) && pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).lock_state_u() == pre.thrd_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
            post.edp_mp.dom().contains(p) && pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).lock_state_u() == pre.edp_mp.spec_index(p).lock_state_u(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.lock_state_u() == pre.cpu_arr.spec_index(i).value.lock_state_u(),
    ensures
        kernel_k_to_kernel_u(*pre) == kernel_k_to_kernel_u(*post),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert(post.irt.view().to_u() == pre.irt.view().to_u() && post.dflt_pt == pre.dflt_pt && post.pci_bars == pre.pci_bars) by {
        reveal(IommuRootTable::to_u); reveal(kernel_cpu_process_thread_nonlock_fields_unchanged);
    };
    kernel_cpu_tlbs_and_nonlock_fields_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_lock_states_unchanged_implies_u_cpu_array(pre, post);
    kernel_lock_states_unchanged_implies_u_container_map(pre, post);
    kernel_lock_states_unchanged_except_tables_of_implies_u_process_map(pre, post, zombie);
    kernel_lock_states_unchanged_implies_u_thread_map(pre, post);
    kernel_lock_states_unchanged_implies_u_endpoint_map(pre, post);
}

/// Unchanged cpu non-lock fields, operation states, and cpu lock modes leave the projected cpu array unchanged.
proof fn kernel_lock_states_unchanged_implies_u_cpu_array(pre: &KernelK, post: &KernelK)
    requires
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.lock_state_u() == pre.cpu_arr.spec_index(i).value.lock_state_u(),
    ensures kernel_k_to_kernel_u(*pre).cpu_arr == kernel_k_to_kernel_u(*post).cpu_arr,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_seqs_equal!(before.cpu_arr == after.cpu_arr, i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
    });
}

/// Unchanged container non-lock fields, quotas, lock modes, and lock owners leave the projected container map unchanged.
pub(super) proof fn kernel_lock_states_unchanged_implies_u_container_map(pre: &KernelK, post: &KernelK)
    requires
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            post.ctn_mp.dom().contains(p) && pre.ctn_mp.dom().contains(p) ==> {
                &&& post.ctn_mp.spec_index(p).lock_state_u() == pre.ctn_mp.spec_index(p).lock_state_u()
                &&& post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
            },
    ensures kernel_k_to_kernel_u(*pre).ctn_mp == kernel_k_to_kernel_u(*post).ctn_mp,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(before.ctn_mp, after.ctn_mp, p => {
        if pre.ctn_mp.dom().contains(p) { kernel_container_projection_at(pre, p); } if post.ctn_mp.dom().contains(p) { kernel_container_projection_at(post, p); }
        reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    });
}

/// Unchanged process, page-table, and IOMMU-table non-lock fields and lock modes, except on the tables of the zombie
/// process `zombie`, if any, leave the projected process map unchanged.
proof fn kernel_lock_states_unchanged_except_tables_of_implies_u_process_map(pre: &KernelK, post: &KernelK, zombie: Option<RwLockProcessPtr>)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        zombie is Some ==> post.prc_mp.dom().contains(zombie->Some_0),
        zombie is Some ==> post.prc_mp.spec_index(zombie->Some_0).view().zombie,
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            post.prc_mp.dom().contains(p) && pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).lock_state_u() == pre.prc_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            post.pt_mp.dom().contains(p) && pre.pt_mp.dom().contains(p) && (zombie is Some ==> p != post.prc_mp.spec_index(zombie->Some_0).view().pt_ptr) ==> {
                &&& post.pt_mp.spec_index(p).lock_state_u() == pre.pt_mp.spec_index(p).lock_state_u()
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
            },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            post.it_mp.dom().contains(p) && pre.it_mp.dom().contains(p) && (zombie is Some ==> Some(p) != post.prc_mp.spec_index(zombie->Some_0).view().it_ptr)
                ==> post.it_mp.spec_index(p).lock_state_u() == pre.it_mp.spec_index(p).lock_state_u(),
    ensures kernel_k_to_kernel_u(*pre).prc_mp == kernel_k_to_kernel_u(*post).prc_mp,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(before.prc_mp, after.prc_mp, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
        if zombie is Some { process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, zombie->Some_0); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, zombie->Some_0); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_process_nonlock_fields_unchanged);
        reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
    });
}

/// Unchanged thread non-lock fields and lock modes leave the projected thread map unchanged.
proof fn kernel_lock_states_unchanged_implies_u_thread_map(pre: &KernelK, post: &KernelK)
    requires
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            post.thrd_mp.dom().contains(p) && pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).lock_state_u() == pre.thrd_mp.spec_index(p).lock_state_u(),
    ensures kernel_k_to_kernel_u(*pre).thrd_mp == kernel_k_to_kernel_u(*post).thrd_mp,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(before.thrd_mp, after.thrd_mp, p => {
        if pre.thrd_mp.dom().contains(p) { kernel_thread_projection_at(pre, p); } if post.thrd_mp.dom().contains(p) { kernel_thread_projection_at(post, p); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
    });
}

/// Unchanged endpoint non-lock fields and lock modes leave the projected endpoint map unchanged.
proof fn kernel_lock_states_unchanged_implies_u_endpoint_map(pre: &KernelK, post: &KernelK)
    requires
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
            post.edp_mp.dom().contains(p) && pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).lock_state_u() == pre.edp_mp.spec_index(p).lock_state_u(),
    ensures kernel_k_to_kernel_u(*pre).edp_mp == kernel_k_to_kernel_u(*post).edp_mp,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(before.edp_mp, after.edp_mp, p => {
        if pre.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
        reveal(kernel_endpoint_nonlock_fields_unchanged);
    });
}

/// Cpu `cpu_id` now running `pcid`, with only a flushed `(cpu_id, pcid)` TLB entry, the `(cpu_id, pcid)` needflush bit, and its own
/// current PCID changed, and with `(cpu_id, pcid)` unmarked or already current when not flushed, changes the projected TLBs only by
/// emptying keys of `cpu_id` under other PCIDs.
pub proof fn kernel_cpu_pcid_switched_implies_u_cpu_tlbs_noncurrent_dropped(pre: &KernelK, post: &KernelK, cpu_id: CpuId, pcid: Pcid, flushed: bool)
    requires
        index_valid(NUM_CPUS, cpu_id),
        post.cpu_tlb.view() == if flushed { pre.cpu_tlb.view().insert((cpu_id, pcid), post.cpu_tlb.spec_index((cpu_id, pcid))) } else { pre.cpu_tlb.view() },
        post.cpu_arr.spec_index(cpu_id).value.view().view().current_pcid == pcid,
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu_id
            ==> post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid,
        pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, cpu_id, pcid),
        !flushed ==> !pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || pre.cpu_arr.spec_index(cpu_id).value.view().view().current_pcid == pcid,
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            kernel_u_cpu_tlbs_noncurrent_dropped(post_u, if flushed { pre_u.cpu_tlb.insert((cpu_id, pcid), post_u.cpu_tlb[(cpu_id, pcid)]) } else { pre_u.cpu_tlb }, cpu_id, pcid)
        }),
{ kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post); }

pub(super) proof fn kernel_context_switch_fields_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, next_thread: RwLockThreadPtr, flushed_pcid: Option<Pcid>)
    requires
        post.inv(),
        kernel_context_switch_fields(pre, post, cpu_id, next_thread, flushed_pcid),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        kernel_u_context_switch_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, next_thread, flushed_pcid),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_context_switch_changed); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let cpu = pre_u.cpu_arr[cpu_id as int];
    let container = pre_u.ctn_mp.spec_index(cpu.owning_ctn);
    let next = pre_u.thrd_mp.spec_index(next_thread);
    let run_queue = container.run_queues[cpu_id as int];
    let requeued = match cpu.current_thrd {
        Some(prev) => pre_u.thrd_mp.insert(prev, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, pending_ret: None, ..pre_u.thrd_mp.spec_index(prev)
        }),
        None => pre_u.thrd_mp,
    };
    assert({
        &&& index_valid(NUM_CPUS, cpu_id)
        &&& !(cpu.state is Off)
        &&& pre_u.ctn_mp.dom().contains(cpu.owning_ctn)
        &&& run_queue.len() > 0
        &&& run_queue[0] == next_thread
        &&& pre_u.thrd_mp.dom().contains(next_thread)
        &&& !next.being_killed
        &&& next.state is SCHEDULED
        &&& next.owning_ctn == cpu.owning_ctn
        &&& pre_u.prc_mp.dom().contains(next.owning_prc)
        &&& cpu.current_thrd != Some(next_thread)
        &&& cpu.current_prc is Some == cpu.current_thrd is Some
        &&& (cpu.current_thrd is Some ==> {
            let prev = pre_u.thrd_mp.spec_index(cpu.current_thrd.unwrap());
            &&& pre_u.thrd_mp.dom().contains(cpu.current_thrd.unwrap())
            &&& !prev.being_killed
            &&& prev.state == (ThreadState::RUNNING { cpu_id })
            &&& prev.owning_prc == cpu.current_prc.unwrap()
            &&& pre_u.prc_mp.dom().contains(cpu.current_prc.unwrap())
            &&& !pre_u.prc_mp.spec_index(cpu.current_prc.unwrap()).being_killed
        })
        &&& flushed_pcid matches Some(pcid) ==> pcid == pre_u.prc_mp.spec_index(next.owning_prc).pcid && cpu.current_prc != Some(next.owning_prc)
    }) by {
        reveal(kernel_context_switch_fields); kernel_cpu_user_projection_at(pre, cpu_id);
        if pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn) { kernel_container_user_projection_at(pre, pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn); }
        if pre.thrd_mp.dom().contains(next_thread) { kernel_thread_user_projection_at(pre, next_thread); }
        if pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(next_thread).view().owning_prc) { kernel_process_user_projection_at(pre, pre.thrd_mp.spec_index(next_thread).view().owning_prc); }
        if let Some(t) = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } }
        if let Some(p) = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_prc { if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } }
    };
    kernel_context_switch_fields_implies_u_cpu_array(pre, post, cpu_id, next_thread, flushed_pcid);
    kernel_context_switch_fields_implies_u_thread_map(pre, post, cpu_id, next_thread, flushed_pcid);
    kernel_context_switch_fields_implies_u_process_map(pre, post, cpu_id, next_thread, flushed_pcid);
    kernel_context_switch_fields_implies_u_container_map(pre, post, cpu_id, next_thread, flushed_pcid);
    assert(post_u == (KernelU {
        cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU {
            state: CpuState::Running, op: CpuOpState::Trap, current_prc: Some(next.owning_prc), current_thrd: Some(next_thread), ..cpu
        }),
        ctn_mp: pre_u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
            run_queues: container.run_queues.update(cpu_id as int, match cpu.current_thrd { Some(prev) => run_queue.skip(1).push(prev), None => run_queue.skip(1) }),
            ..container
        }),
        thrd_mp: requeued.insert(next_thread, ThreadU { state: ThreadState::RUNNING { cpu_id }, last_cpu: cpu_id, pending_ret: None, ..next }),
        cpu_tlb: post_u.cpu_tlb,
        ..pre_u
    })) by {
        reveal(kernel_context_switch_fields); reveal(kernel_endpoint_nonlock_fields_unchanged);
        assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(IommuRootTable::to_u); };
        assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
    };
    assert(kernel_u_cpu_tlbs_noncurrent_dropped(post_u, match flushed_pcid { Some(pcid) => pre_u.cpu_tlb.insert((cpu_id, pcid), post_u.cpu_tlb[(cpu_id, pcid)]), None => pre_u.cpu_tlb },
        cpu_id, pre_u.prc_mp.spec_index(next.owning_prc).pcid)) by {
        let next_prc_ptr = pre.thrd_mp.spec_index(next_thread).view().owning_prc;
        reveal(kernel_context_switch_fields); kernel_thread_user_projection_at(pre, next_thread); kernel_process_user_projection_at(pre, next_prc_ptr);
        kernel_cpu_pcid_switched_implies_u_cpu_tlbs_noncurrent_dropped(pre, post, cpu_id, pre.prc_mp.spec_index(next_prc_ptr).view_rodata().view().pcid, flushed_pcid is Some);
    };
    if let Some(pcid) = flushed_pcid {
        assert(cpu_tlb_subset_of_cacheable(*post, cpu_id, pcid, post.cpu_tlb.spec_index((cpu_id, pcid)), post.cpu_tlb.structure_cache((cpu_id, pcid)))) by { reveal(kernel_context_switch_fields); };
        cpu_tlb_subset_of_cacheable_implies_cpu_tlb_subset_of_cacheable_u(post, cpu_id, pcid, post.cpu_tlb.spec_index((cpu_id, pcid)), post.cpu_tlb.structure_cache((cpu_id, pcid)));
    }
}

/// The context-switch fields project to the cpu array with only `cpu_id` running `next_thread`.
proof fn kernel_context_switch_fields_implies_u_cpu_array(pre: &KernelK, post: &KernelK, cpu_id: CpuId, next_thread: RwLockThreadPtr, flushed_pcid: Option<Pcid>)
    requires kernel_context_switch_fields(pre, post, cpu_id, next_thread, flushed_pcid),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let cpu = pre_u.cpu_arr[cpu_id as int];
            post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU {
                state: CpuState::Running, op: CpuOpState::Trap, current_prc: Some(pre_u.thrd_mp.spec_index(next_thread).owning_prc), current_thrd: Some(next_thread), ..cpu
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_context_switch_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(next_thread) { kernel_thread_user_projection_at(pre, next_thread); } if index_valid(NUM_CPUS, cpu_id) { kernel_cpu_user_projection_at(pre, cpu_id); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let cpu = pre_u.cpu_arr[cpu_id as int];
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU {
        state: CpuState::Running, op: CpuOpState::Trap, current_prc: Some(pre_u.thrd_mp.spec_index(next_thread).owning_prc), current_thrd: Some(next_thread), ..cpu
    }), i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
}

/// The context-switch fields project to the thread map with the previous thread requeued and `next_thread` running.
proof fn kernel_context_switch_fields_implies_u_thread_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, next_thread: RwLockThreadPtr, flushed_pcid: Option<Pcid>)
    requires
        kernel_context_switch_fields(pre, post, cpu_id, next_thread, flushed_pcid),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        cpu_fp_wf(post.cpu_fp.view().view(), post.cpu_arr),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let next = pre_u.thrd_mp.spec_index(next_thread);
            let requeued = match pre_u.cpu_arr[cpu_id as int].current_thrd {
                Some(prev) => pre_u.thrd_mp.insert(prev, ThreadU {
                    state: ThreadState::SCHEDULED { cpu_id }, pending_ret: None, ..pre_u.thrd_mp.spec_index(prev)
                }),
                None => pre_u.thrd_mp,
            };
            post_u.thrd_mp == requeued.insert(next_thread, ThreadU { state: ThreadState::RUNNING { cpu_id }, last_cpu: cpu_id, pending_ret: None, ..next })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    assert(post.cpu_fp.view().view().len() == NUM_CPUS) by { reveal(cpu_fp_wf); };
    reveal(kernel_context_switch_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_user_projection_at(pre, cpu_id); if pre.thrd_mp.dom().contains(next_thread) { kernel_thread_user_projection_at(pre, next_thread); }
    if let Some(prev) = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd { if pre.thrd_mp.dom().contains(prev) { kernel_thread_user_projection_at(pre, prev); } }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let next = pre_u.thrd_mp.spec_index(next_thread);
    let requeued = match pre_u.cpu_arr[cpu_id as int].current_thrd {
        Some(prev) => pre_u.thrd_mp.insert(prev, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, pending_ret: None, ..pre_u.thrd_mp.spec_index(prev)
        }),
        None => pre_u.thrd_mp,
    };
    assert_maps_equal!(post_u.thrd_mp, requeued.insert(next_thread, ThreadU {
        state: ThreadState::RUNNING { cpu_id }, last_cpu: cpu_id, pending_ret: None, ..next
    }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); }
        thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
        let c = post.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
        if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
    });
}

/// The context-switch fields leave the process map projection unchanged.
proof fn kernel_context_switch_fields_implies_u_process_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, next_thread: RwLockThreadPtr, flushed_pcid: Option<Pcid>)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_context_switch_fields(pre, post, cpu_id, next_thread, flushed_pcid),
    ensures kernel_k_to_kernel_u_unfolded(*post).prc_mp == kernel_k_to_kernel_u_unfolded(*pre).prc_mp,
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_context_switch_fields); reveal(kernel_process_nonlock_fields_unchanged); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
    });
}

/// The context-switch fields project to the container map with only the cpu's own shard rotated.
proof fn kernel_context_switch_fields_implies_u_container_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, next_thread: RwLockThreadPtr, flushed_pcid: Option<Pcid>)
    requires
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        kernel_context_switch_fields(pre, post, cpu_id, next_thread, flushed_pcid),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let cpu = pre_u.cpu_arr[cpu_id as int];
            let container = pre_u.ctn_mp.spec_index(cpu.owning_ctn);
            let run_queue = container.run_queues[cpu_id as int];
            post_u.ctn_mp == pre_u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
                run_queues: container.run_queues.update(cpu_id as int, match cpu.current_thrd { Some(prev) => run_queue.skip(1).push(prev), None => run_queue.skip(1) }),
                ..container
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_context_switch_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_user_projection_at(pre, cpu_id);
    if pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn) { kernel_container_user_projection_at(pre, pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let cpu = pre_u.cpu_arr[cpu_id as int];
    let container = pre_u.ctn_mp.spec_index(cpu.owning_ctn);
    let run_queue = container.run_queues[cpu_id as int];
    let new_c = ContainerU {
        run_queues: container.run_queues.update(cpu_id as int, match cpu.current_thrd { Some(prev) => run_queue.skip(1).push(prev), None => run_queue.skip(1) }),
        ..container
    };
    assert(post_u.ctn_mp[cpu.owning_ctn] == new_c) by { kernel_container_user_projection_at(post, cpu.owning_ctn); reveal(container_scheduler_wf); };
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp.insert(cpu.owning_ctn, new_c), c => {
        if pre.ctn_mp.dom().contains(c) && c != cpu.owning_ctn {
            kernel_container_user_projection_at(pre, c); kernel_container_user_projection_at(post, c); reveal(container_scheduler_wf);
        }
    });
}

pub(super) proof fn kernel_rebalance_pull_fields_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, victim_cpu_id: CpuId, thread: RwLockThreadPtr)
    requires
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        kernel_rebalance_pull_fields(pre, post, cpu_id, victim_cpu_id, thread),
    ensures
        kernel_u_rebalance_pull_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, victim_cpu_id, thread),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_rebalance_pull_changed); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(kernel_u_rebalance_pull_changed(pre_u, post_u, cpu_id, victim_cpu_id, thread)) by {
        reveal(kernel_rebalance_pull_fields); kernel_cpu_user_projection_at(pre, cpu_id); kernel_cpu_user_projection_at(pre, victim_cpu_id);
        kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
        if pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn) { kernel_container_user_projection_at(pre, pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn); }
        if pre.thrd_mp.dom().contains(thread) { kernel_thread_user_projection_at(pre, thread); }
        let cpu = pre_u.cpu_arr[cpu_id as int];
        let container = pre_u.ctn_mp.spec_index(cpu.owning_ctn);
        let queues = container.run_queues;
        assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
        assert(post_u.edp_mp == pre_u.edp_mp && post_u.prc_mp == pre_u.prc_mp) by {
            reveal(kernel_k_to_kernel_u); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post); kernel_process_maps_unchanged_implies_u_process_map(pre, post);
        };
        assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
            run_queues: queues.update(victim_cpu_id as int, queues[victim_cpu_id as int].skip(1)).update(cpu_id as int, queues[cpu_id as int].push(thread)), ..container
        }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } reveal(container_scheduler_wf); });
        assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thread, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, ..pre_u.thrd_mp.spec_index(thread)
        }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    };
}

pub(super) proof fn kernel_rebalance_orphan_pull_fields_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, victim_cpu_id: CpuId, thread: RwLockThreadPtr)
    requires
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        kernel_rebalance_orphan_pull_fields(pre, post, cpu_id, victim_cpu_id, thread),
    ensures
        kernel_u_rebalance_orphan_pull_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, victim_cpu_id, thread),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_rebalance_orphan_pull_changed); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(kernel_u_rebalance_orphan_pull_changed(pre_u, post_u, cpu_id, victim_cpu_id, thread)) by {
        reveal(kernel_rebalance_orphan_pull_fields); kernel_cpu_user_projection_at(pre, cpu_id); kernel_cpu_user_projection_at(pre, victim_cpu_id);
        kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
        if pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn) { kernel_container_user_projection_at(pre, pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn); }
        if pre.thrd_mp.dom().contains(thread) { kernel_thread_user_projection_at(pre, thread); }
        let cpu = pre_u.cpu_arr[cpu_id as int];
        let container = pre_u.ctn_mp.spec_index(cpu.owning_ctn);
        let queues = container.run_queues;
        assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
        assert(post_u.edp_mp == pre_u.edp_mp && post_u.prc_mp == pre_u.prc_mp) by {
            reveal(kernel_k_to_kernel_u); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post); kernel_process_maps_unchanged_implies_u_process_map(pre, post);
        };
        assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp.insert(cpu.owning_ctn, ContainerU {
            run_queues: queues.update(victim_cpu_id as int, queues[victim_cpu_id as int].skip(1)).update(cpu_id as int, queues[cpu_id as int].push(thread)), ..container
        }), c => {
            if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); }
            if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); container_cpu_set_wf_container_at(post.ctn_mp, post.cpu_set_mp, c); }
            reveal(container_scheduler_wf);
        });
        assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thread, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, ..pre_u.thrd_mp.spec_index(thread)
        }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    };
}

/// Write-locking or unlocking a process's page table and IOMMU table, changing the root table and the IOTLB, replacing
/// one thread's progress, and changing the process's K-only state changes exactly those parts of the complete projection.
pub proof fn kernel_process_tables_lock_state_and_progress_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, process: RwLockProcessPtr, pagetable: RwLockPageTableRoot, thread: RwLockThreadPtr, lock: bool,
)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        typed_lock_maps_aligned(post, lctx),
        pre.prc_mp.dom().contains(process),
        !pre.prc_mp.spec_index(process).view().zombie,
        pre.prc_mp.spec_index(process).view().pt_ptr == pagetable,
        *post == (KernelK { pt_mp: post.pt_mp, it_mp: post.it_mp, irt: post.irt, iommu_tlb: post.iommu_tlb, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..*pre }),
        post.prc_mp.unchanged_except(&pre.prc_mp, process),
        post.prc_mp.spec_index(process).view() == (Process { state: post.prc_mp.spec_index(process).view().state, ..pre.prc_mp.spec_index(process).view() }),
        post.prc_mp.spec_index(process).view_rodata() == pre.prc_mp.spec_index(process).view_rodata(),
        post.prc_mp.spec_index(process).view_ghost() == pre.prc_mp.spec_index(process).view_ghost(),
        post.prc_mp.spec_index(process).locking_thread() == pre.prc_mp.spec_index(process).locking_thread(),
        post.prc_mp.spec_index(process).being_killed() == pre.prc_mp.spec_index(process).being_killed(),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)] pre.pt_mp.dom().contains(p) ==> {
            &&& post.pt_mp.spec_index(p).view().higher == pre.pt_mp.spec_index(p).view().higher
            &&& p != pagetable ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
        },
        lock ==> typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable, TypedLockMode::Write),
        !lock ==> post.pt_mp.spec_index(pagetable).locking_thread() is None,
        post.it_mp.dom() == pre.it_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)] pre.it_mp.dom().contains(p) ==> {
            &&& post.it_mp.spec_index(p).view() == pre.it_mp.spec_index(p).view()
            &&& Some(p) != pre.prc_mp.spec_index(process).view().it_ptr ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
        },
        pre.prc_mp.spec_index(process).view().it_ptr is Some && lock
            ==> typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), pre.prc_mp.spec_index(process).view().it_ptr->Some_0, TypedLockMode::Write),
        pre.prc_mp.spec_index(process).view().it_ptr is Some && !lock ==> post.it_mp.spec_index(pre.prc_mp.spec_index(process).view().it_ptr->Some_0).locking_thread() is None,
        pre.thrd_mp.dom().contains(thread),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thread),
        post.thrd_mp.spec_index(thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress, exited: post.thrd_mp.spec_index(thread).view().exited, ..pre.thrd_mp.spec_index(thread).view() }),
        post.thrd_mp.spec_index(thread).locking_thread() == pre.thrd_mp.spec_index(thread).locking_thread(),
        post.thrd_mp.spec_index(thread).being_killed() == pre.thrd_mp.spec_index(thread).being_killed(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let process_u = a.prc_mp[process];
            let state = if lock { LockStateU::WriteLocked { writer: lctx.cpu_id() } } else { LockStateU::Unlocked };
            &&& a.thrd_mp.dom().contains(thread)
            &&& a.prc_mp.dom().contains(process)
            &&& process_u.pt is Some
            &&& (process_u.it is Some) == (pre.prc_mp.spec_index(process).view().it_ptr is Some)
            &&& a.iommu_root_table == pre.irt.view().to_u()
            &&& a.iommu_tlb == pre.iommu_tlb.view()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                thrd_mp: a.thrd_mp.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thrd_mp[thread] }),
                prc_mp: a.prc_mp.insert(process, ProcessU {
                    pt: Some(PageTableU { lock_state: state, ..process_u.pt->Some_0 }),
                    it: match process_u.it { Some(t) => Some(PageTableU { lock_state: state, ..t }), None => None },
                    ..process_u
                }),
                iommu_root_table: post.irt.view().to_u(),
                iommu_tlb: post.iommu_tlb.view(),
                ..a
            })
        }),
{
    if lock {
        post.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
        if pre.prc_mp.spec_index(process).view().it_ptr is Some {
            post.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), pre.prc_mp.spec_index(process).view().it_ptr->Some_0);
        }
    }
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_thread_projection_at(pre, thread); kernel_process_projection_at(pre, process);
    kernel_thread_progress_changed_implies_u_thread_map(pre, post, thread);
    kernel_process_tables_lock_state_changed_implies_u_process_map(pre, post, process, pagetable, lock, lctx.cpu_id());
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
}

pub proof fn kernel_restored_locks_implies_u_eq(pre: &KernelK, post: &KernelK, cpu: CpuId, container: Option<RwLockContainerPtr>,
    process: Option<RwLockProcessPtr>, thread: Option<RwLockThreadPtr>, endpoint: Option<RwLockEndpointPtr>, table: Option<RwLockPageTableRoot>)
    requires
        post.inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
        post.irt.view().owners() == pre.irt.view().owners(),
        post.irt.view().iommu_roots() == pre.irt.view().iommu_roots(),
        post.cpu_tlb.view() == pre.cpu_tlb.view(),
        post.iommu_tlb.view() == pre.iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        post.cpu_arr.spec_index(cpu).value.lock_state_u() == pre.cpu_arr.spec_index(cpu).value.lock_state_u(),
        post.it_mp == pre.it_mp,
        forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
            pre.pt_mp.dom().contains(p) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks,
        match container {
            Some(p) => {
                &&& post.ctn_mp.unchanged_except(&pre.ctn_mp, p)
                &&& post.ctn_mp.spec_index(p).lock_state_u() == pre.ctn_mp.spec_index(p).lock_state_u()
                &&& post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
            },
            None => post.ctn_mp == pre.ctn_mp,
        },
        match process {
            Some(p) => {
                &&& post.prc_mp.unchanged_except(&pre.prc_mp, p)
                &&& post.prc_mp.spec_index(p).lock_state_u() == pre.prc_mp.spec_index(p).lock_state_u()
            },
            None => post.prc_mp == pre.prc_mp,
        },
        match thread {
            Some(p) => {
                &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, p)
                &&& post.thrd_mp.spec_index(p).lock_state_u() == pre.thrd_mp.spec_index(p).lock_state_u()
            },
            None => post.thrd_mp == pre.thrd_mp,
        },
        match endpoint {
            Some(p) => {
                &&& post.edp_mp.unchanged_except(&pre.edp_mp, p)
                &&& post.edp_mp.spec_index(p).lock_state_u() == pre.edp_mp.spec_index(p).lock_state_u()
            },
            None => post.edp_mp == pre.edp_mp,
        },
        match table {
            Some(p) => {
                &&& post.pt_mp.unchanged_except(&pre.pt_mp, p)
                &&& post.pt_mp.spec_index(p).lock_state_u() == pre.pt_mp.spec_index(p).lock_state_u()
            },
            None => post.pt_mp == pre.pt_mp,
        },
    ensures kernel_k_to_kernel_u(*post) == kernel_k_to_kernel_u(*pre),
{ kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(pre, post); }

/// Publishing the staged root of `child` under `parent` from `before` to `after`, then moving the Off cpu `transfer_cpu_id` and
/// `thread_page` from `parent` to `child` from `after` to `post`, is the creation of that container root on the projection.
pub proof fn kernel_container_root_created_implies_u_step(
    before: &KernelK, after: &KernelK, post: &KernelK, parent: RwLockContainerPtr, child: RwLockContainerPtr, process: RwLockProcessPtr, thread: RwLockThreadPtr,
    transfer_cpu_id: CpuId, funding: usize, process_quota: usize, moved: Set<PagePtr>, thread_page: PagePtr, pcid_allocator: RwLockPcidAllocatorPtr,
    progress: Option<SyscallProgress>, cpu_id: CpuId,
)
    requires
        before.inv(),
        before.ctn_mp.dom().contains(parent),
        !before.ctn_mp.dom().contains(child),
        !before.prc_mp.dom().contains(process),
        index_valid(NUM_CPUS, transfer_cpu_id),
        before.cpu_arr.spec_index(transfer_cpu_id).value.view().view().state is Off,
        before.cpu_arr.spec_index(transfer_cpu_id).value.view().view().owning_ctn == parent,
        kernel_cpu_nonlock_fields_unchanged(before.cpu_arr, after.cpu_arr),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        after.cpu_regs.view().view() == before.cpu_regs.view().view(),
        after.cpu_fp.view().view() == before.cpu_fp.view().view(),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view(),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        after.cpu_arr.spec_index(transfer_cpu_id).value.wlocked_by_thread(cpu_id),
        forall|i: CpuId| #![trigger after.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != transfer_cpu_id ==>
            after.cpu_arr.spec_index(i).value.locking_thread() == before.cpu_arr.spec_index(i).value.locking_thread(),
        after.edp_mp == before.edp_mp,
        after.it_mp == before.it_mp,
        after.irt == before.irt,
        after.cpu_tlb == before.cpu_tlb,
        after.pcid_needflush == before.pcid_needflush,
        after.iommu_tlb == before.iommu_tlb,
        after.dflt_pt == before.dflt_pt,
        after.pci_bars == before.pci_bars,
        after.cpu_offline_mp.dom().contains(cpu_offline_flags_ptr(child)),
        cpu_offline_requests_of(after.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(child))) == Seq::new(NUM_CPUS as nat, |i: int| false),
        forall|c: RwLockContainerPtr| #![trigger after.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))] before.ctn_mp.dom().contains(c) ==>
            after.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c)) == before.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c)),
        forall|p: RwLockCpuSetPtr| #![trigger after.cpu_set_mp.spec_index(p)] before.cpu_set_mp.dom().contains(p) ==>
            after.cpu_set_mp.spec_index(p).locking_thread() == before.cpu_set_mp.spec_index(p).locking_thread() && after.cpu_set_mp.spec_index(p).being_killed() == before.cpu_set_mp.spec_index(p).being_killed(),
        before.thrd_mp.spec_index(thread).view().quota_4k >= 8 + funding,
        after.thrd_mp.unchanged_except(&before.thrd_mp, thread),
        after.thrd_mp.spec_index(thread).being_killed() == before.thrd_mp.spec_index(thread).being_killed(),
        after.thrd_mp.spec_index(thread).locking_thread() == before.thrd_mp.spec_index(thread).locking_thread(),
        after.thrd_mp.spec_index(thread).view().state == before.thrd_mp.spec_index(thread).view().state,
        after.thrd_mp.spec_index(thread).view().caller == before.thrd_mp.spec_index(thread).view().caller,
        after.thrd_mp.spec_index(thread).view().callee == before.thrd_mp.spec_index(thread).view().callee,
        after.thrd_mp.spec_index(thread).view().owning_ctn == before.thrd_mp.spec_index(thread).view().owning_ctn,
        after.thrd_mp.spec_index(thread).view().owning_prc == before.thrd_mp.spec_index(thread).view().owning_prc,
        after.thrd_mp.spec_index(thread).view().last_cpu == before.thrd_mp.spec_index(thread).view().last_cpu,
        after.thrd_mp.spec_index(thread).view().quota_4k == before.thrd_mp.spec_index(thread).view().quota_4k - 8 - funding,
        after.thrd_mp.spec_index(thread).view().quota_2m == before.thrd_mp.spec_index(thread).view().quota_2m - 2,
        after.thrd_mp.spec_index(thread).view().quota_1g == before.thrd_mp.spec_index(thread).view().quota_1g,
        after.thrd_mp.spec_index(thread).view().edp_descriptors.view() == before.thrd_mp.spec_index(thread).view().edp_descriptors.view(),
        after.thrd_mp.spec_index(thread).view().blocking_edp_ptr == before.thrd_mp.spec_index(thread).view().blocking_edp_ptr,
        after.thrd_mp.spec_index(thread).view().ipc_payload == before.thrd_mp.spec_index(thread).view().ipc_payload,
        after.thrd_mp.spec_index(thread).view().pager_edp_idx == before.thrd_mp.spec_index(thread).view().pager_edp_idx,
        after.thrd_mp.spec_index(thread).view().pending_ret == before.thrd_mp.spec_index(thread).view().pending_ret,
        after.thrd_mp.spec_index(thread).view().trap_frame == before.thrd_mp.spec_index(thread).view().trap_frame,
        after.thrd_mp.spec_index(thread).view().uses_fp == before.thrd_mp.spec_index(thread).view().uses_fp,
        after.thrd_mp.spec_index(thread).view().fp_area == before.thrd_mp.spec_index(thread).view().fp_area,
        after.thrd_mp.spec_index(thread).view().syscall_progress.view() == progress,
        after.ctn_mp.dom() == before.ctn_mp.dom().insert(child),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)] before.ctn_mp.dom().contains(c) ==> {
            &&& after.ctn_mp.spec_index(c).view_rodata() == before.ctn_mp.spec_index(c).view_rodata()
            &&& after.ctn_mp.spec_index(c).view().uppertree_seq == before.ctn_mp.spec_index(c).view().uppertree_seq
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_thrds == before.ctn_mp.spec_index(c).view_ghost().owned_thrds
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_prcs == before.ctn_mp.spec_index(c).view_ghost().owned_prcs
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_edps == before.ctn_mp.spec_index(c).view_ghost().owned_edps
            &&& after.ctn_mp.spec_index(c).view_ghost().subtree_set.view() == if before.ctn_mp.spec_index(parent).view().uppertree_seq.view().push(parent).contains(c) {
                before.ctn_mp.spec_index(c).view_ghost().subtree_set.view().insert(child)
            } else { before.ctn_mp.spec_index(c).view_ghost().subtree_set.view() }
            &&& after.ctn_mp.spec_index(c).view() == (Container { children: after.ctn_mp.spec_index(c).view().children,
                owned_pgs: after.ctn_mp.spec_index(c).view().owned_pgs, ..before.ctn_mp.spec_index(c).view() })
            &&& after.ctn_mp.spec_index(c).view().children.view() == if c == parent { before.ctn_mp.spec_index(c).view().children.view().push(child) } else { before.ctn_mp.spec_index(c).view().children.view() }
            &&& c != parent ==> after.ctn_mp.spec_index(c).view().owned_pgs == before.ctn_mp.spec_index(c).view().owned_pgs
            &&& after.ctn_mp.spec_index(c).locking_thread() == before.ctn_mp.spec_index(c).locking_thread()
            &&& after.ctn_mp.spec_index(c).write_owner_u() == before.ctn_mp.spec_index(c).write_owner_u()
            &&& after.ctn_mp.spec_index(c).being_killed() == before.ctn_mp.spec_index(c).being_killed()
        },
        after.ctn_mp.spec_index(parent).view().owned_pgs.view().subset_of(before.ctn_mp.spec_index(parent).view().owned_pgs.view()),
        moved.subset_of(before.ctn_mp.spec_index(parent).view().owned_pgs.view()),
        after.ctn_mp.spec_index(parent).view().owned_pgs.view() == before.ctn_mp.spec_index(parent).view().owned_pgs.view().difference(moved),
        after.ctn_mp.spec_index(parent).view().owned_pgs.view().contains(thread_page),
        moved.contains(child),
        moved.contains(process),
        moved.contains(after.ctn_mp.spec_index(child).view_rodata().view().cpu_set),
        after.cpu_set_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().cpu_set).wlocked_by_thread(cpu_id),
        !after.cpu_set_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().cpu_set).being_killed(),
        after.ctn_mp.spec_index(child).wlocked_by_thread(cpu_id),
        after.ctn_mp.spec_index(child).write_owner_u() == Some(LockOwnerId::Some(0)),
        !after.ctn_mp.spec_index(child).being_killed(),
        !after.ctn_mp.spec_index(child).view().zombie,
        after.ctn_mp.spec_index(child).view().children.view().len() == 0,
        after.ctn_mp.spec_index(child).view().uppertree_seq.view() == before.ctn_mp.spec_index(parent).view().uppertree_seq.view().push(parent),
        after.ctn_mp.spec_index(child).view_ghost().subtree_set.view().is_empty(),
        after.ctn_mp.spec_index(child).view().root_prc == process,
        after.ctn_mp.spec_index(child).view_ghost().owned_prcs.view() == set![process],
        after.ctn_mp.spec_index(child).view_ghost().owned_thrds.view().is_empty(),
        after.ctn_mp.spec_index(child).view_ghost().owned_edps.view().is_empty(),
        after.ctn_mp.spec_index(child).view().owned_pgs.view() == moved,
        after.ctn_mp.spec_index(child).view_rodata().view().parent == Some(parent),
        after.ctn_mp.spec_index(child).view_rodata().view().depth == before.ctn_mp.spec_index(parent).view_rodata().view().depth + 1,
        scheduler_shards_of(after.sched_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().sched_ptr)) == Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
        after.ctn_mp.spec_index(child).view_rodata().view().pcid_allc_ptr == pcid_allocator,
        after.pcid_allc_mp.spec_index(pcid_allocator).view().free_stack.view() == pcid_initial_free_stack(),
        after.allc_4k_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allc_ptr_4k).quota.view().view() == funding - process_quota,
        after.allc_2m_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allc_ptr_2m).quota.view().view() == 0,
        after.allc_1g_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allc_ptr_1g).quota.view().view() == 0,
        forall|p: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(p)] before.sched_mp.dom().contains(p) ==>
            scheduler_shards_of(after.sched_mp.spec_index(p)) == scheduler_shards_of(before.sched_mp.spec_index(p)),
        forall|p: RwLockPcidAllocatorPtr| #![trigger after.pcid_allc_mp.spec_index(p)] before.pcid_allc_mp.dom().contains(p) ==>
            after.pcid_allc_mp.spec_index(p).view().free_stack.view() == before.pcid_allc_mp.spec_index(p).view().free_stack.view(),
        before.allc_4k_mp.dom().subset_of(after.allc_4k_mp.dom()),
        forall|p: RwLockPageAllocatorPtr| #![trigger after.allc_4k_mp.spec_index(p)] before.allc_4k_mp.dom().contains(p) ==>
            after.allc_4k_mp.spec_index(p).quota.view().view() == before.allc_4k_mp.spec_index(p).quota.view().view(),
        before.allc_2m_mp.dom().subset_of(after.allc_2m_mp.dom()),
        forall|p: RwLockPageAllocatorPtr| #![trigger after.allc_2m_mp.spec_index(p)] before.allc_2m_mp.dom().contains(p) ==>
            after.allc_2m_mp.spec_index(p).quota.view().view() == before.allc_2m_mp.spec_index(p).quota.view().view(),
        forall|p: RwLockPageAllocatorPtr| #![trigger after.allc_1g_mp.spec_index(p)] before.allc_1g_mp.dom().contains(p) ==>
            after.allc_1g_mp.spec_index(p).quota.view().view() == before.allc_1g_mp.spec_index(p).quota.view().view(),
        after.prc_mp.dom() == before.prc_mp.dom().insert(process),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) ==> after.prc_mp.spec_index(p) == before.prc_mp.spec_index(p),
        after.prc_mp.spec_index(process).wlocked_by_thread(cpu_id),
        !after.prc_mp.spec_index(process).being_killed(),
        !after.prc_mp.spec_index(process).view().zombie,
        after.prc_mp.spec_index(process).view().it_ptr is None,
        after.prc_mp.spec_index(process).view().quota_4k == process_quota,
        after.prc_mp.spec_index(process).view().quota_2m == 0,
        after.prc_mp.spec_index(process).view().quota_1g == 0,
        after.prc_mp.spec_index(process).view_rodata().view().parent is None,
        after.prc_mp.spec_index(process).view_rodata().view().owning_ctn == child,
        after.prc_mp.spec_index(process).view_rodata().view().depth == 0,
        after.prc_mp.spec_index(process).view_rodata().view().pcid == 1usize,
        after.prc_mp.spec_index(process).view().children.view().len() == 0,
        after.prc_mp.spec_index(process).view().owned_thrds.view().len() == 0,
        after.prc_mp.spec_index(process).view().uppertree_seq.view().len() == 0,
        after.prc_mp.spec_index(process).view_ghost().subtree_set.view().is_empty(),
        before.pt_mp.dom().subset_of(after.pt_mp.dom()),
        forall|p: RwLockPageTableRoot| #![trigger after.pt_mp.spec_index(p)] before.pt_mp.dom().contains(p)
            ==> after.pt_mp.spec_index(p) == before.pt_mp.spec_index(p) && after.pt_lower.view().spec_index(p) == before.pt_lower.view().spec_index(p),
        after.pt_mp.dom().contains(after.prc_mp.spec_index(process).view().pt_ptr),
        after.pt_mp.spec_index(after.prc_mp.spec_index(process).view().pt_ptr).wlocked_by_thread(cpu_id),
        whole_pagetable(after.pt_mp, after.pt_lower.view(), after.prc_mp.spec_index(process).view().pt_ptr).is_empty(),
        after.pt_mp.spec_index(after.prc_mp.spec_index(process).view().pt_ptr).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        moved.len() == 2 * 512 + 8 + funding,
        after.inv(),
        post.inv(),
        *post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, cpu_arr: post.cpu_arr, cpu_set_mp: post.cpu_set_mp, sched_mp: post.sched_mp, ..*after }),
        post.cpu_arr.entries_unchanged_except(&after.cpu_arr, transfer_cpu_id),
        post.cpu_arr.spec_index(transfer_cpu_id).value.view().view().owning_ctn == child,
        post.cpu_arr.spec_index(transfer_cpu_id).value.view().view().state == after.cpu_arr.spec_index(transfer_cpu_id).value.view().view().state,
        post.cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_prc == after.cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_prc,
        post.cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_thrd == after.cpu_arr.spec_index(transfer_cpu_id).value.view().view().current_thrd,
        post.cpu_arr.spec_index(transfer_cpu_id).value.locking_thread() is None,
        post.cpu_arr.spec_index(transfer_cpu_id).value.being_killed() == after.cpu_arr.spec_index(transfer_cpu_id).value.being_killed(),
        forall|s: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(s)] after.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(post.sched_mp.spec_index(s)) == scheduler_shards_of(after.sched_mp.spec_index(s)),
        parent != child,
        post.cpu_set_mp.spec_index(after.ctn_mp.spec_index(parent).view_rodata().view().cpu_set).locking_thread() is None,
        post.cpu_set_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().cpu_set).locking_thread() is None,
        forall|p: RwLockCpuSetPtr| #![trigger post.cpu_set_mp.spec_index(p)] after.cpu_set_mp.dom().contains(p) && p != after.ctn_mp.spec_index(parent).view_rodata().view().cpu_set
            && p != after.ctn_mp.spec_index(child).view_rodata().view().cpu_set ==> post.cpu_set_mp.spec_index(p).locking_thread() == after.cpu_set_mp.spec_index(p).locking_thread(),
        forall|p: RwLockCpuSetPtr| #![trigger post.cpu_set_mp.spec_index(p)] after.cpu_set_mp.dom().contains(p) ==> post.cpu_set_mp.spec_index(p).being_killed() == after.cpu_set_mp.spec_index(p).being_killed(),
        post.ctn_mp.dom() == after.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] after.ctn_mp.dom().contains(c) ==> {
            &&& post.ctn_mp.spec_index(c).view_rodata() == after.ctn_mp.spec_index(c).view_rodata()
            &&& post.ctn_mp.spec_index(c).view_ghost() == after.ctn_mp.spec_index(c).view_ghost()
            &&& post.ctn_mp.spec_index(c).locking_thread() == after.ctn_mp.spec_index(c).locking_thread()
            &&& post.ctn_mp.spec_index(c).write_owner_u() == after.ctn_mp.spec_index(c).write_owner_u()
            &&& post.ctn_mp.spec_index(c).being_killed() == after.ctn_mp.spec_index(c).being_killed()
            &&& post.ctn_mp.spec_index(c).view() == (Container { owned_pgs: post.ctn_mp.spec_index(c).view().owned_pgs, ..after.ctn_mp.spec_index(c).view() })
            &&& post.ctn_mp.spec_index(c).view().owned_pgs.view() == if c == parent { after.ctn_mp.spec_index(c).view().owned_pgs.view().remove(thread_page) }
                else if c == child { after.ctn_mp.spec_index(c).view().owned_pgs.view().insert(thread_page) } else { after.ctn_mp.spec_index(c).view().owned_pgs.view() }
        },
    ensures
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(thread),
        kernel_k_to_kernel_u(*before).thrd_mp[thread].syscall_progress == before.thrd_mp.spec_index(thread).view().syscall_progress.view(),
        kernel_u_container_root_created(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*post), parent, child, process, thread, transfer_cpu_id, funding, process_quota, progress, cpu_id),
        kernel_k_to_kernel_u(*post).ctn_mp[parent].children.last() == child,
        kernel_k_to_kernel_u(*post).ctn_mp[child].root_prc == process,
{
    let pre_u = kernel_k_to_kernel_u(*before);
    let published_u = kernel_k_to_kernel_u(*after);
    let post_u = kernel_k_to_kernel_u(*post);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_thread_projection_at(before, thread);
    assert(kernel_u_container_root_published(pre_u, published_u, parent, child, process, thread, transfer_cpu_id, funding, process_quota, moved, thread_page, progress, cpu_id)) by {
        reveal(kernel_u_container_root_published); kernel_cpu_projection_at(before, transfer_cpu_id);
        kernel_container_root_published_implies_u_cpu_array(before, after, transfer_cpu_id, cpu_id);
        kernel_container_root_published_implies_u_thread_map(before, after, thread, funding, progress);
        kernel_container_root_published_implies_u_process_map(before, after, child, process, process_quota, cpu_id); kernel_process_projection_at(after, process);
        kernel_container_root_published_implies_u_container_map(before, after, parent, child, process, funding, process_quota, moved, thread_page, pcid_allocator, cpu_id);
        kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
        assert(cpu_tlb_to_u(*before) == cpu_tlb_to_u(*after)) by { reveal(kernel_cpu_nonlock_fields_unchanged); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after); };
    };
    kernel_cpu_and_page_owner_changed_implies_u_step(after, post, transfer_cpu_id, parent, child, thread_page);
    reveal(kernel_u_container_root_published); reveal(kernel_u_cpu_and_page_owner_changed); reveal(kernel_u_container_root_created);
    assert_sets_equal!(post_u.ctn_mp.dom(), pre_u.ctn_mp.dom().insert(child));
    assert_sets_equal!(pre_u.ctn_mp[parent].owned_pgs.difference(post_u.ctn_mp[parent].owned_pgs), moved.insert(thread_page));
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(transfer_cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, owning_ctn: child, ..pre_u.cpu_arr[transfer_cpu_id as int] }));
}

/// Publishing a container root projects to the cpu array with only `transfer_cpu_id` write-locked.
proof fn kernel_container_root_published_implies_u_cpu_array(before: &KernelK, after: &KernelK, transfer_cpu_id: CpuId, cpu_id: CpuId)
    requires
        index_valid(NUM_CPUS, transfer_cpu_id),
        kernel_cpu_nonlock_fields_unchanged(before.cpu_arr, after.cpu_arr),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        after.cpu_arr.spec_index(transfer_cpu_id).value.wlocked_by_thread(cpu_id),
        forall|i: CpuId| #![trigger after.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != transfer_cpu_id ==>
            after.cpu_arr.spec_index(i).value.locking_thread() == before.cpu_arr.spec_index(i).value.locking_thread(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).cpu_arr == pre.cpu_arr.update(transfer_cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.cpu_arr[transfer_cpu_id as int] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); reveal(kernel_cpu_nonlock_fields_unchanged);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_seqs_equal!(post.cpu_arr == pre.cpu_arr.update(transfer_cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.cpu_arr[transfer_cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
    });
}

/// Publishing a container root projects to the thread map with only `thread` charged the funding and given `progress`.
proof fn kernel_container_root_published_implies_u_thread_map(before: &KernelK, after: &KernelK, thread: RwLockThreadPtr, funding: usize, progress: Option<SyscallProgress>)
    requires
        after.cpu_regs.view().view() == before.cpu_regs.view().view(),
        after.cpu_fp.view().view() == before.cpu_fp.view().view(),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view(),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        before.thrd_mp.spec_index(thread).view().quota_4k >= 8 + funding,
        after.thrd_mp.unchanged_except(&before.thrd_mp, thread),
        after.thrd_mp.spec_index(thread).being_killed() == before.thrd_mp.spec_index(thread).being_killed(),
        after.thrd_mp.spec_index(thread).locking_thread() == before.thrd_mp.spec_index(thread).locking_thread(),
        after.thrd_mp.spec_index(thread).view().state == before.thrd_mp.spec_index(thread).view().state,
        after.thrd_mp.spec_index(thread).view().caller == before.thrd_mp.spec_index(thread).view().caller,
        after.thrd_mp.spec_index(thread).view().callee == before.thrd_mp.spec_index(thread).view().callee,
        after.thrd_mp.spec_index(thread).view().owning_ctn == before.thrd_mp.spec_index(thread).view().owning_ctn,
        after.thrd_mp.spec_index(thread).view().owning_prc == before.thrd_mp.spec_index(thread).view().owning_prc,
        after.thrd_mp.spec_index(thread).view().last_cpu == before.thrd_mp.spec_index(thread).view().last_cpu,
        after.thrd_mp.spec_index(thread).view().quota_4k == before.thrd_mp.spec_index(thread).view().quota_4k - 8 - funding,
        after.thrd_mp.spec_index(thread).view().quota_2m == before.thrd_mp.spec_index(thread).view().quota_2m - 2,
        after.thrd_mp.spec_index(thread).view().quota_1g == before.thrd_mp.spec_index(thread).view().quota_1g,
        after.thrd_mp.spec_index(thread).view().edp_descriptors.view() == before.thrd_mp.spec_index(thread).view().edp_descriptors.view(),
        after.thrd_mp.spec_index(thread).view().blocking_edp_ptr == before.thrd_mp.spec_index(thread).view().blocking_edp_ptr,
        after.thrd_mp.spec_index(thread).view().ipc_payload == before.thrd_mp.spec_index(thread).view().ipc_payload,
        after.thrd_mp.spec_index(thread).view().pager_edp_idx == before.thrd_mp.spec_index(thread).view().pager_edp_idx,
        after.thrd_mp.spec_index(thread).view().pending_ret == before.thrd_mp.spec_index(thread).view().pending_ret,
        after.thrd_mp.spec_index(thread).view().trap_frame == before.thrd_mp.spec_index(thread).view().trap_frame,
        after.thrd_mp.spec_index(thread).view().uses_fp == before.thrd_mp.spec_index(thread).view().uses_fp,
        after.thrd_mp.spec_index(thread).view().fp_area == before.thrd_mp.spec_index(thread).view().fp_area,
        after.thrd_mp.spec_index(thread).view().syscall_progress.view() == progress,
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).thrd_mp == pre.thrd_mp.insert(thread, ThreadU {
                quota_4k: (pre.thrd_mp[thread].quota_4k - 8 - funding) as usize, quota_2m: (pre.thrd_mp[thread].quota_2m - 2) as usize,
                syscall_progress: progress, ..pre.thrd_mp[thread]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.thrd_mp, pre.thrd_mp.insert(thread, ThreadU {
        quota_4k: (pre.thrd_mp[thread].quota_4k - 8 - funding) as usize, quota_2m: (pre.thrd_mp[thread].quota_2m - 2) as usize,
        syscall_progress: progress, ..pre.thrd_mp[thread]
    }), t => {
        if t != thread && after.thrd_mp.dom().contains(t) && before.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(before, after, t); }
        else { if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); } }
    });
}

/// Publishing a container root projects to the process map with only the new write-locked root `process` added.
proof fn kernel_container_root_published_implies_u_process_map(before: &KernelK, after: &KernelK, child: RwLockContainerPtr, process: RwLockProcessPtr, process_quota: usize, cpu_id: CpuId)
    requires
        process_objects_wf(before.prc_mp),
        process_pagetable_wf(before.prc_mp, before.pt_mp),
        !before.prc_mp.dom().contains(process),
        after.it_mp == before.it_mp,
        after.prc_mp.dom() == before.prc_mp.dom().insert(process),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) ==> after.prc_mp.spec_index(p) == before.prc_mp.spec_index(p),
        after.prc_mp.spec_index(process).wlocked_by_thread(cpu_id),
        !after.prc_mp.spec_index(process).being_killed(),
        !after.prc_mp.spec_index(process).view().zombie,
        after.prc_mp.spec_index(process).view().it_ptr is None,
        after.prc_mp.spec_index(process).view().quota_4k == process_quota,
        after.prc_mp.spec_index(process).view().quota_2m == 0,
        after.prc_mp.spec_index(process).view().quota_1g == 0,
        after.prc_mp.spec_index(process).view_rodata().view().parent is None,
        after.prc_mp.spec_index(process).view_rodata().view().owning_ctn == child,
        after.prc_mp.spec_index(process).view_rodata().view().depth == 0,
        after.prc_mp.spec_index(process).view().children.view().len() == 0,
        after.prc_mp.spec_index(process).view().owned_thrds.view().len() == 0,
        after.prc_mp.spec_index(process).view().uppertree_seq.view().len() == 0,
        after.prc_mp.spec_index(process).view_ghost().subtree_set.view().is_empty(),
        before.pt_mp.dom().subset_of(after.pt_mp.dom()),
        forall|p: RwLockPageTableRoot| #![trigger after.pt_mp.spec_index(p)] before.pt_mp.dom().contains(p)
            ==> after.pt_mp.spec_index(p) == before.pt_mp.spec_index(p) && after.pt_lower.view().spec_index(p) == before.pt_lower.view().spec_index(p),
        after.pt_mp.dom().contains(after.prc_mp.spec_index(process).view().pt_ptr),
        after.pt_mp.spec_index(after.prc_mp.spec_index(process).view().pt_ptr).wlocked_by_thread(cpu_id),
        whole_pagetable(after.pt_mp, after.pt_lower.view(), after.prc_mp.spec_index(process).view().pt_ptr).is_empty(),
        after.pt_mp.spec_index(after.prc_mp.spec_index(process).view().pt_ptr).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            post.prc_mp == pre.prc_mp.insert(process, ProcessU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false,
                pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                    mapping_1g: Map::empty(), pt_window_locks: Map::empty(), pci_functions: Map::empty() }),
                it: None, pcid: post.prc_mp[process].pcid, owning_ctn: child, quota_4k: process_quota, quota_2m: 0, quota_1g: 0,
                parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_thrds: Seq::empty(), being_killed: false,
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_process_projection_at(after, process);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.prc_mp[process].pt->Some_0.mapping_1g, Map::empty());
    assert_maps_equal!(post.prc_mp[process].pt->Some_0.pci_functions, Map::empty());
    assert_seqs_equal!(post.prc_mp[process].children == Seq::empty());
    assert_seqs_equal!(post.prc_mp[process].uppertree_seq == Seq::empty());
    assert_seqs_equal!(post.prc_mp[process].owned_thrds == Seq::empty());
    assert_maps_equal!(post.prc_mp, pre.prc_mp.insert(process, ProcessU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false,
        pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
            mapping_1g: Map::empty(), pt_window_locks: Map::empty(), pci_functions: Map::empty() }),
        it: None, pcid: post.prc_mp[process].pcid, owning_ctn: child, quota_4k: process_quota, quota_2m: 0, quota_1g: 0,
        parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_thrds: Seq::empty(), being_killed: false,
    }), p => {
        if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); process_pagetable_wf_process_at(before.prc_mp, before.pt_mp, p); }
    });
}

/// Publishing a container root projects to the container map with `child` added under `parent`, the moved pages taken
/// from `parent`, and `child` recorded in every ancestor's subtree.
proof fn kernel_container_root_published_implies_u_container_map(
    before: &KernelK, after: &KernelK, parent: RwLockContainerPtr, child: RwLockContainerPtr, process: RwLockProcessPtr, funding: usize, process_quota: usize,
    moved: Set<PagePtr>, thread_page: PagePtr, pcid_allocator: RwLockPcidAllocatorPtr, cpu_id: CpuId,
)
    requires
        container_scheduler_wf(before.ctn_mp, before.sched_mp),
        container_pcid_allocator_wf(before.ctn_mp, before.pcid_allc_mp),
        container_allocator_wf(before.ctn_mp, before.allc_4k_mp, before.allc_2m_mp, before.allc_1g_mp),
        container_cpu_set_wf(before.ctn_mp, before.cpu_set_mp),
        before.ctn_mp.dom().contains(parent),
        !before.ctn_mp.dom().contains(child),
        after.cpu_offline_mp.dom().contains(cpu_offline_flags_ptr(child)),
        cpu_offline_requests_of(after.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(child))) == Seq::new(NUM_CPUS as nat, |i: int| false),
        forall|c: RwLockContainerPtr| #![trigger after.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))] before.ctn_mp.dom().contains(c) ==>
            after.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c)) == before.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c)),
        forall|p: RwLockCpuSetPtr| #![trigger after.cpu_set_mp.spec_index(p)] before.cpu_set_mp.dom().contains(p) ==>
            after.cpu_set_mp.spec_index(p).locking_thread() == before.cpu_set_mp.spec_index(p).locking_thread() && after.cpu_set_mp.spec_index(p).being_killed() == before.cpu_set_mp.spec_index(p).being_killed(),
        after.ctn_mp.dom() == before.ctn_mp.dom().insert(child),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)] before.ctn_mp.dom().contains(c) ==> {
            &&& after.ctn_mp.spec_index(c).view_rodata() == before.ctn_mp.spec_index(c).view_rodata()
            &&& after.ctn_mp.spec_index(c).view().uppertree_seq == before.ctn_mp.spec_index(c).view().uppertree_seq
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_thrds == before.ctn_mp.spec_index(c).view_ghost().owned_thrds
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_prcs == before.ctn_mp.spec_index(c).view_ghost().owned_prcs
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_edps == before.ctn_mp.spec_index(c).view_ghost().owned_edps
            &&& after.ctn_mp.spec_index(c).view_ghost().subtree_set.view() == if before.ctn_mp.spec_index(parent).view().uppertree_seq.view().push(parent).contains(c) {
                before.ctn_mp.spec_index(c).view_ghost().subtree_set.view().insert(child)
            } else { before.ctn_mp.spec_index(c).view_ghost().subtree_set.view() }
            &&& after.ctn_mp.spec_index(c).view() == (Container { children: after.ctn_mp.spec_index(c).view().children,
                owned_pgs: after.ctn_mp.spec_index(c).view().owned_pgs, ..before.ctn_mp.spec_index(c).view() })
            &&& after.ctn_mp.spec_index(c).view().children.view() == if c == parent { before.ctn_mp.spec_index(c).view().children.view().push(child) } else { before.ctn_mp.spec_index(c).view().children.view() }
            &&& c != parent ==> after.ctn_mp.spec_index(c).view().owned_pgs == before.ctn_mp.spec_index(c).view().owned_pgs
            &&& after.ctn_mp.spec_index(c).locking_thread() == before.ctn_mp.spec_index(c).locking_thread()
            &&& after.ctn_mp.spec_index(c).write_owner_u() == before.ctn_mp.spec_index(c).write_owner_u()
            &&& after.ctn_mp.spec_index(c).being_killed() == before.ctn_mp.spec_index(c).being_killed()
        },
        after.ctn_mp.spec_index(parent).view().owned_pgs.view().subset_of(before.ctn_mp.spec_index(parent).view().owned_pgs.view()),
        moved.subset_of(before.ctn_mp.spec_index(parent).view().owned_pgs.view()),
        after.ctn_mp.spec_index(parent).view().owned_pgs.view() == before.ctn_mp.spec_index(parent).view().owned_pgs.view().difference(moved),
        after.ctn_mp.spec_index(parent).view().owned_pgs.view().contains(thread_page),
        moved.contains(after.ctn_mp.spec_index(child).view_rodata().view().cpu_set),
        after.cpu_set_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().cpu_set).wlocked_by_thread(cpu_id),
        !after.cpu_set_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().cpu_set).being_killed(),
        after.ctn_mp.spec_index(child).wlocked_by_thread(cpu_id),
        after.ctn_mp.spec_index(child).write_owner_u() == Some(LockOwnerId::Some(0)),
        !after.ctn_mp.spec_index(child).being_killed(),
        !after.ctn_mp.spec_index(child).view().zombie,
        after.ctn_mp.spec_index(child).view().children.view().len() == 0,
        after.ctn_mp.spec_index(child).view().uppertree_seq.view() == before.ctn_mp.spec_index(parent).view().uppertree_seq.view().push(parent),
        after.ctn_mp.spec_index(child).view_ghost().subtree_set.view().is_empty(),
        after.ctn_mp.spec_index(child).view().root_prc == process,
        after.ctn_mp.spec_index(child).view_ghost().owned_prcs.view() == set![process],
        after.ctn_mp.spec_index(child).view_ghost().owned_thrds.view().is_empty(),
        after.ctn_mp.spec_index(child).view_ghost().owned_edps.view().is_empty(),
        after.ctn_mp.spec_index(child).view().owned_pgs.view() == moved,
        after.ctn_mp.spec_index(child).view_rodata().view().parent == Some(parent),
        after.ctn_mp.spec_index(child).view_rodata().view().depth == before.ctn_mp.spec_index(parent).view_rodata().view().depth + 1,
        scheduler_shards_of(after.sched_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().sched_ptr)) == Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
        after.ctn_mp.spec_index(child).view_rodata().view().pcid_allc_ptr == pcid_allocator,
        after.pcid_allc_mp.spec_index(pcid_allocator).view().free_stack.view() == pcid_initial_free_stack(),
        after.allc_4k_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allc_ptr_4k).quota.view().view() == funding - process_quota,
        after.allc_2m_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allc_ptr_2m).quota.view().view() == 0,
        after.allc_1g_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allc_ptr_1g).quota.view().view() == 0,
        forall|p: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(p)] before.sched_mp.dom().contains(p) ==>
            scheduler_shards_of(after.sched_mp.spec_index(p)) == scheduler_shards_of(before.sched_mp.spec_index(p)),
        forall|p: RwLockPcidAllocatorPtr| #![trigger after.pcid_allc_mp.spec_index(p)] before.pcid_allc_mp.dom().contains(p) ==>
            after.pcid_allc_mp.spec_index(p).view().free_stack.view() == before.pcid_allc_mp.spec_index(p).view().free_stack.view(),
        before.allc_4k_mp.dom().subset_of(after.allc_4k_mp.dom()),
        forall|p: RwLockPageAllocatorPtr| #![trigger after.allc_4k_mp.spec_index(p)] before.allc_4k_mp.dom().contains(p) ==>
            after.allc_4k_mp.spec_index(p).quota.view().view() == before.allc_4k_mp.spec_index(p).quota.view().view(),
        before.allc_2m_mp.dom().subset_of(after.allc_2m_mp.dom()),
        forall|p: RwLockPageAllocatorPtr| #![trigger after.allc_2m_mp.spec_index(p)] before.allc_2m_mp.dom().contains(p) ==>
            after.allc_2m_mp.spec_index(p).quota.view().view() == before.allc_2m_mp.spec_index(p).quota.view().view(),
        forall|p: RwLockPageAllocatorPtr| #![trigger after.allc_1g_mp.spec_index(p)] before.allc_1g_mp.dom().contains(p) ==>
            after.allc_1g_mp.spec_index(p).quota.view().view() == before.allc_1g_mp.spec_index(p).quota.view().view(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            let ancestors = pre.ctn_mp[parent].uppertree_seq.push(parent);
            &&& post.ctn_mp.dom() == pre.ctn_mp.dom().insert(child)
            &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp[c]] pre.ctn_mp.dom().contains(c) ==> post.ctn_mp[c] == (ContainerU {
                    children: if c == parent { pre.ctn_mp[c].children.push(child) } else { pre.ctn_mp[c].children },
                    subtree_set: if ancestors.contains(c) { pre.ctn_mp[c].subtree_set.insert(child) } else { pre.ctn_mp[c].subtree_set },
                    owned_pgs: if c == parent { post.ctn_mp[parent].owned_pgs } else { pre.ctn_mp[c].owned_pgs },
                    ..pre.ctn_mp[c]
                })
            &&& post.ctn_mp[parent].owned_pgs.subset_of(pre.ctn_mp[parent].owned_pgs)
            &&& pre.ctn_mp[parent].owned_pgs.difference(post.ctn_mp[parent].owned_pgs) == moved
            &&& !moved.contains(thread_page)
            &&& post.ctn_mp[parent].owned_pgs.contains(thread_page)
            &&& moved.contains(post.ctn_mp[child].cpu_set)
            &&& post.ctn_mp[child] == (ContainerU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, write_owner: Some(LockOwnerId::Some(0)), zombie: false, children: Seq::empty(), uppertree_seq: ancestors, subtree_set: Set::empty(),
                root_prc: process, owned_prcs: set![process], owned_thrds: Set::empty(), owned_edps: Set::empty(), owned_pgs: moved,
                parent: Some(parent), depth: (pre.ctn_mp[parent].depth + 1) as usize, run_queues: Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
                cpu_set: post.ctn_mp[child].cpu_set, cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id },
                cpu_offline_requests: Seq::new(NUM_CPUS as nat, |i: int| false), free_pcids: pcid_initial_free_stack(),
                quota_4k: (funding - process_quota) as usize, quota_2m: 0, quota_1g: 0, being_killed: false, cpu_set_killed: false,
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_container_projection_at(before, parent); kernel_container_projection_at(after, parent); kernel_container_projection_at(after, child);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let ancestors = pre.ctn_mp[parent].uppertree_seq.push(parent);
    assert_maps_equal!(post.ctn_mp, Map::new(pre.ctn_mp.dom(), |c: RwLockContainerPtr| ContainerU {
        children: if c == parent { pre.ctn_mp[c].children.push(child) } else { pre.ctn_mp[c].children },
        subtree_set: if ancestors.contains(c) { pre.ctn_mp[c].subtree_set.insert(child) } else { pre.ctn_mp[c].subtree_set },
        owned_pgs: if c == parent { post.ctn_mp[parent].owned_pgs } else { pre.ctn_mp[c].owned_pgs }, ..pre.ctn_mp[c]
    }).insert(child, post.ctn_mp[child]), c => {
        if before.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(before, c); kernel_container_projection_at(after, c);
            container_scheduler_wf_container_at(before.ctn_mp, before.sched_mp, c); container_allocator_wf_at(before.ctn_mp, before.allc_4k_mp, before.allc_2m_mp, before.allc_1g_mp, c);
            reveal(container_pcid_allocator_wf); reveal(container_cpu_set_wf);
        }
    });
    assert_seqs_equal!(post.ctn_mp[child].children == Seq::empty());
    assert_sets_equal!(post.ctn_mp[child].owned_pgs, moved);
    assert_sets_equal!(pre.ctn_mp[parent].owned_pgs.difference(post.ctn_mp[parent].owned_pgs), moved);
}

pub proof fn kernel_cpu_and_page_owner_changed_implies_u_step(before: &KernelK, after: &KernelK, cpu: CpuId, source: RwLockContainerPtr, target: RwLockContainerPtr, page: PagePtr)
    requires
        before.inv(),
        after.inv(),
        index_valid(NUM_CPUS, cpu),
        *after == (KernelK { pg_arr: after.pg_arr, ctn_mp: after.ctn_mp, cpu_arr: after.cpu_arr,
            cpu_set_mp: after.cpu_set_mp, sched_mp: after.sched_mp, ..*before }),
        after.cpu_arr.entries_unchanged_except(&before.cpu_arr, cpu),
        after.cpu_arr.spec_index(cpu).value.view().view().owning_ctn == target,
        after.cpu_arr.spec_index(cpu).value.view().view().state == before.cpu_arr.spec_index(cpu).value.view().view().state,
        after.cpu_arr.spec_index(cpu).value.view().view().current_prc == before.cpu_arr.spec_index(cpu).value.view().view().current_prc,
        after.cpu_arr.spec_index(cpu).value.view().view().current_thrd == before.cpu_arr.spec_index(cpu).value.view().view().current_thrd,
        after.cpu_arr.spec_index(cpu).value.locking_thread() is None,
        after.cpu_arr.spec_index(cpu).value.being_killed() == before.cpu_arr.spec_index(cpu).value.being_killed(),
        forall|s: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(s)] before.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(after.sched_mp.spec_index(s)) == scheduler_shards_of(before.sched_mp.spec_index(s)),
        source != target,
        before.ctn_mp.dom().contains(source),
        before.ctn_mp.dom().contains(target),
        before.ctn_mp.spec_index(source).view().owned_pgs.view().contains(page),
        after.cpu_set_mp.spec_index(before.ctn_mp.spec_index(source).view_rodata().view().cpu_set).locking_thread() is None,
        after.cpu_set_mp.spec_index(before.ctn_mp.spec_index(target).view_rodata().view().cpu_set).locking_thread() is None,
        forall|p: RwLockCpuSetPtr| #![trigger after.cpu_set_mp.spec_index(p)] before.cpu_set_mp.dom().contains(p) && p != before.ctn_mp.spec_index(source).view_rodata().view().cpu_set
            && p != before.ctn_mp.spec_index(target).view_rodata().view().cpu_set ==> after.cpu_set_mp.spec_index(p).locking_thread() == before.cpu_set_mp.spec_index(p).locking_thread(),
        forall|p: RwLockCpuSetPtr| #![trigger after.cpu_set_mp.spec_index(p)] before.cpu_set_mp.dom().contains(p) ==> after.cpu_set_mp.spec_index(p).being_killed() == before.cpu_set_mp.spec_index(p).being_killed(),
        after.ctn_mp.dom() == before.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)] before.ctn_mp.dom().contains(c) ==> {
            &&& after.ctn_mp.spec_index(c).view_rodata() == before.ctn_mp.spec_index(c).view_rodata()
            &&& after.ctn_mp.spec_index(c).view_ghost() == before.ctn_mp.spec_index(c).view_ghost()
            &&& after.ctn_mp.spec_index(c).locking_thread() == before.ctn_mp.spec_index(c).locking_thread()
            &&& after.ctn_mp.spec_index(c).write_owner_u() == before.ctn_mp.spec_index(c).write_owner_u()
            &&& after.ctn_mp.spec_index(c).being_killed() == before.ctn_mp.spec_index(c).being_killed()
            &&& after.ctn_mp.spec_index(c).view() == (Container { owned_pgs: after.ctn_mp.spec_index(c).view().owned_pgs, ..before.ctn_mp.spec_index(c).view() })
            &&& after.ctn_mp.spec_index(c).view().owned_pgs.view() == if c == source { before.ctn_mp.spec_index(c).view().owned_pgs.view().remove(page) }
                else if c == target { before.ctn_mp.spec_index(c).view().owned_pgs.view().insert(page) } else { before.ctn_mp.spec_index(c).view().owned_pgs.view() }
        },
    ensures
        kernel_u_cpu_and_page_owner_changed(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu, source, target, page),
{
    reveal(kernel_u_cpu_and_page_owner_changed);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_owner_changed_implies_u_cpu_array(before, after, cpu, target);
    assert(after.cpu_arr.spec_index(cpu).value.view().view().current_pcid == before.cpu_arr.spec_index(cpu).value.view().view().current_pcid) by {
        cpu_op_wf_at(after.cpu_op.view().view(), after.cpu_arr, cpu);
        cpu_hw_cr3_pcid_wf_at(before.cpu_hw_cr3_pcid, before.cpu_arr, before.pcid_needflush, before.cpu_op.view().view(), cpu);
        cpu_hw_cr3_pcid_wf_at(after.cpu_hw_cr3_pcid, after.cpu_arr, after.pcid_needflush, after.cpu_op.view().view(), cpu);
    };
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    kernel_page_owner_changed_implies_u_container_map(before, after, source, target, page);
    kernel_process_maps_unchanged_implies_u_process_map(before, after); kernel_thread_map_unchanged_implies_u_thread_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

pub proof fn kernel_peer_scheduled_and_locks_released_implies_u_step(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu_id: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
)
    requires
        (after.cpu_op.view().view()[cpu_id as int] is User) == (before.cpu_op.view().view()[cpu_id as int] is User),
        after.inv(),
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, wake_cpu_id),
        before.thrd_mp.dom().contains(caller),
        before.thrd_mp.dom().contains(peer),
        caller != peer,
        before.edp_mp.dom().contains(endpoint),
        !(before.thrd_mp.spec_index(peer).view().state is SCHEDULED),
        !(before.thrd_mp.spec_index(peer).view().state is RUNNING),
        !(before.thrd_mp.spec_index(peer).view().state is KILLED),
        !(before.thrd_mp.spec_index(peer).view().state is ZOMBIE),
        descriptor matches Some((receiver, index)) ==> (receiver == caller || receiver == peer) && edp_idx_valid(index),
        *after == (KernelK { cpu_arr: after.cpu_arr, cpu_op: after.cpu_op, prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, edp_mp: after.edp_mp, sched_mp: after.sched_mp, ..*before }),
        kernel_cpu_nonlock_fields_unchanged(before.cpu_arr, after.cpu_arr),
        forall|i: CpuId| #![trigger after.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> after.cpu_op.view().view()[i as int] == before.cpu_op.view().view()[i as int],
        kernel_process_nonlock_fields_unchanged(before.prc_mp, after.prc_mp),
        after.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        forall|i: CpuId| #![trigger after.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu_id ==>
            after.cpu_arr.spec_index(i).value.locking_thread() == before.cpu_arr.spec_index(i).value.locking_thread(),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) ==>
            after.prc_mp.spec_index(p).locking_thread() == before.prc_mp.spec_index(p).locking_thread(),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] before.thrd_mp.dom().contains(t) ==> {
            &&& after.thrd_mp.spec_index(t).view().state == if t == peer { ThreadState::SCHEDULED { cpu_id: wake_cpu_id } } else { before.thrd_mp.spec_index(t).view().state }
            &&& after.thrd_mp.spec_index(t).view().caller == before.thrd_mp.spec_index(t).view().caller
            &&& after.thrd_mp.spec_index(t).view().callee == before.thrd_mp.spec_index(t).view().callee
            &&& after.thrd_mp.spec_index(t).view().owning_ctn == before.thrd_mp.spec_index(t).view().owning_ctn
            &&& after.thrd_mp.spec_index(t).view().owning_prc == before.thrd_mp.spec_index(t).view().owning_prc
            &&& after.thrd_mp.spec_index(t).view().last_cpu == before.thrd_mp.spec_index(t).view().last_cpu
            &&& after.thrd_mp.spec_index(t).view().quota_4k == before.thrd_mp.spec_index(t).view().quota_4k
            &&& after.thrd_mp.spec_index(t).view().quota_2m == before.thrd_mp.spec_index(t).view().quota_2m
            &&& after.thrd_mp.spec_index(t).view().quota_1g == before.thrd_mp.spec_index(t).view().quota_1g
            &&& after.thrd_mp.spec_index(t).view().edp_descriptors.view() == if descriptor is Some && t == descriptor->Some_0.0 {
                before.thrd_mp.spec_index(t).view().edp_descriptors.view().update(descriptor->Some_0.1 as int, Some(endpoint))
            } else { before.thrd_mp.spec_index(t).view().edp_descriptors.view() }
            &&& after.thrd_mp.spec_index(t).view().blocking_edp_ptr == if t == peer { None } else { before.thrd_mp.spec_index(t).view().blocking_edp_ptr }
            &&& after.thrd_mp.spec_index(t).view().ipc_payload == if t == peer { IpcPayload::Empty } else { before.thrd_mp.spec_index(t).view().ipc_payload }
            &&& after.thrd_mp.spec_index(t).view().pager_edp_idx == before.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& after.thrd_mp.spec_index(t).view().pending_ret == if t == peer { Some(result) } else { before.thrd_mp.spec_index(t).view().pending_ret }
            &&& after.thrd_mp.spec_index(t).view().trap_frame == before.thrd_mp.spec_index(t).view().trap_frame
            &&& after.thrd_mp.spec_index(t).view().uses_fp == before.thrd_mp.spec_index(t).view().uses_fp
            &&& after.thrd_mp.spec_index(t).view().fp_area == before.thrd_mp.spec_index(t).view().fp_area
            &&& t != caller ==> after.thrd_mp.spec_index(t).view().syscall_progress == before.thrd_mp.spec_index(t).view().syscall_progress
            &&& after.thrd_mp.spec_index(t).being_killed() == before.thrd_mp.spec_index(t).being_killed()
            &&& if t == caller || t == peer { after.thrd_mp.spec_index(t).locking_thread() is None }
                else { after.thrd_mp.spec_index(t).locking_thread() == before.thrd_mp.spec_index(t).locking_thread() }
        },
        after.edp_mp.dom() == before.edp_mp.dom(),
        forall|e: RwLockEndpointPtr| #![trigger after.edp_mp.spec_index(e)] before.edp_mp.dom().contains(e) ==> {
            &&& after.edp_mp.spec_index(e).view().queue.view() == if e == endpoint && dequeue { before.edp_mp.spec_index(e).view().queue.view().skip(1) } else { before.edp_mp.spec_index(e).view().queue.view() }
            &&& after.edp_mp.spec_index(e).view().queue_state == before.edp_mp.spec_index(e).view().queue_state
            &&& after.edp_mp.spec_index(e).view().owning_ctn == before.edp_mp.spec_index(e).view().owning_ctn
            &&& after.edp_mp.spec_index(e).view().owning_thrds.view()
                == if e == endpoint && descriptor is Some { before.edp_mp.spec_index(e).view().owning_thrds.view().insert(descriptor->Some_0) } else { before.edp_mp.spec_index(e).view().owning_thrds.view() }
            &&& after.edp_mp.spec_index(e).being_killed() == before.edp_mp.spec_index(e).being_killed()
            &&& if e == endpoint { after.edp_mp.spec_index(e).locking_thread() is None } else { after.edp_mp.spec_index(e).locking_thread() == before.edp_mp.spec_index(e).locking_thread() }
        },
        after.sched_mp.dom() == before.sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(s)] before.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(after.sched_mp.spec_index(s)) == if s == before.ctn_mp.spec_index(before.thrd_mp.spec_index(peer).view().owning_ctn).view_rodata().view().sched_ptr {
                scheduler_shards_of(before.sched_mp.spec_index(s)).update(wake_cpu_id as int, scheduler_shards_of(before.sched_mp.spec_index(s))[wake_cpu_id as int].push(peer))
            } else { scheduler_shards_of(before.sched_mp.spec_index(s)) },
    ensures
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
        kernel_k_to_kernel_u(*before).thrd_mp.dom().contains(caller),
        kernel_k_to_kernel_u(*before).thrd_mp[caller].syscall_progress == before.thrd_mp.spec_index(caller).view().syscall_progress.view(),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            let threads = match descriptor {
                Some((receiver, index)) => pre.thrd_mp.insert(receiver, ThreadU { edp_descriptors: pre.thrd_mp[receiver].edp_descriptors.update(index as int, Some(endpoint)), ..pre.thrd_mp[receiver] }),
                None => pre.thrd_mp,
            };
            let container = pre.thrd_mp[peer].owning_ctn;
            post == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_arr[cpu_id as int] }),
                ctn_mp: pre.ctn_mp.insert(container, ContainerU {
                    run_queues: pre.ctn_mp[container].run_queues.update(wake_cpu_id as int, pre.ctn_mp[container].run_queues[wake_cpu_id as int].push(peer)),
                    ..pre.ctn_mp[container]
                }),
                thrd_mp: threads.insert(caller, ThreadU {
                    lock_state: LockStateU::Unlocked, syscall_progress: after.thrd_mp.spec_index(caller).view().syscall_progress.view(), ..threads[caller]
                }).insert(peer, ThreadU {
                    lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id }, blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pending_ret: Some(result), ..threads[peer]
                }),
                edp_mp: pre.edp_mp.insert(endpoint, EndpointU { lock_state: LockStateU::Unlocked,
                    queue: if dequeue { pre.edp_mp[endpoint].queue.skip(1) } else { pre.edp_mp[endpoint].queue },
                    owning_thrds: if descriptor is Some { pre.edp_mp[endpoint].owning_thrds.insert(descriptor->Some_0) } else { pre.edp_mp[endpoint].owning_thrds }, ..pre.edp_mp[endpoint]
                }),
                ..pre
            })
        }),
{
    // The per-map facts are taken under each case of `descriptor`, so the solver decides the case before using them.
    if descriptor is Some {
        kernel_peer_scheduled_and_locks_released_implies_u_cpu_array(before, after, cpu_id, caller, peer, wake_cpu_id, endpoint, result, dequeue, descriptor);
        kernel_peer_scheduled_and_locks_released_implies_u_process_map(before, after, cpu_id, caller, peer, wake_cpu_id, endpoint, result, dequeue, descriptor);
        kernel_peer_scheduled_and_locks_released_implies_u_container_map(before, after, cpu_id, caller, peer, wake_cpu_id, endpoint, result, dequeue, descriptor);
        kernel_peer_scheduled_and_locks_released_implies_u_thread_map(before, after, cpu_id, caller, peer, wake_cpu_id, endpoint, result, dequeue, descriptor);
    } else {
        kernel_peer_scheduled_and_locks_released_implies_u_cpu_array(before, after, cpu_id, caller, peer, wake_cpu_id, endpoint, result, dequeue, descriptor);
        kernel_peer_scheduled_and_locks_released_implies_u_process_map(before, after, cpu_id, caller, peer, wake_cpu_id, endpoint, result, dequeue, descriptor);
        kernel_peer_scheduled_and_locks_released_implies_u_container_map(before, after, cpu_id, caller, peer, wake_cpu_id, endpoint, result, dequeue, descriptor);
        kernel_peer_scheduled_and_locks_released_implies_u_thread_map(before, after, cpu_id, caller, peer, wake_cpu_id, endpoint, result, dequeue, descriptor);
    }
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_thread_projection_at(before, caller); kernel_thread_projection_at(before, peer);
    assert(cpu_tlb_to_u(*before) == cpu_tlb_to_u(*after)) by { reveal(kernel_cpu_nonlock_fields_unchanged); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after); };
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.edp_mp, pre.edp_mp.insert(endpoint, EndpointU { lock_state: LockStateU::Unlocked,
        queue: if dequeue { pre.edp_mp[endpoint].queue.skip(1) } else { pre.edp_mp[endpoint].queue },
        owning_thrds: if descriptor is Some { pre.edp_mp[endpoint].owning_thrds.insert(descriptor->Some_0) } else { pre.edp_mp[endpoint].owning_thrds }, ..pre.edp_mp[endpoint]
    }), e => { if before.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(before, e); kernel_endpoint_projection_at(after, e); } });
}

/// The peer-scheduled transition projects to the cpu array with only `cpu_id` unlocked.
proof fn kernel_peer_scheduled_and_locks_released_implies_u_cpu_array(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu_id: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        kernel_cpu_nonlock_fields_unchanged(before.cpu_arr, after.cpu_arr),
        forall|i: CpuId| #![trigger after.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> after.cpu_op.view().view()[i as int] == before.cpu_op.view().view()[i as int],
        after.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        forall|i: CpuId| #![trigger after.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu_id ==>
            after.cpu_arr.spec_index(i).value.locking_thread() == before.cpu_arr.spec_index(i).value.locking_thread(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).cpu_arr == pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_arr[cpu_id as int] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); reveal(kernel_cpu_nonlock_fields_unchanged);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_seqs_equal!(post.cpu_arr == pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
    });
}

/// The peer-scheduled transition leaves the process map projection unchanged.
proof fn kernel_peer_scheduled_and_locks_released_implies_u_process_map(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu_id: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
)
    requires
        *after == (KernelK { cpu_arr: after.cpu_arr, cpu_op: after.cpu_op, prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, edp_mp: after.edp_mp, sched_mp: after.sched_mp, ..*before }),
        kernel_process_nonlock_fields_unchanged(before.prc_mp, after.prc_mp),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) ==>
            after.prc_mp.spec_index(p).locking_thread() == before.prc_mp.spec_index(p).locking_thread(),
    ensures kernel_k_to_kernel_u(*after).prc_mp == kernel_k_to_kernel_u(*before).prc_mp,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); reveal(kernel_process_nonlock_fields_unchanged);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.prc_mp, pre.prc_mp, p => { if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); } });
}

/// The peer-scheduled transition projects to the container map with `peer` pushed on shard `wake_cpu_id` of its container's scheduler.
proof fn kernel_peer_scheduled_and_locks_released_implies_u_container_map(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu_id: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
)
    requires
        container_thread_wf(after.ctn_mp, after.thrd_mp),
        container_scheduler_wf(after.ctn_mp, after.sched_mp),
        index_valid(NUM_CPUS, wake_cpu_id),
        before.thrd_mp.dom().contains(peer),
        *after == (KernelK { cpu_arr: after.cpu_arr, cpu_op: after.cpu_op, prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, edp_mp: after.edp_mp, sched_mp: after.sched_mp, ..*before }),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        after.thrd_mp.spec_index(peer).view().owning_ctn == before.thrd_mp.spec_index(peer).view().owning_ctn,
        after.sched_mp.dom() == before.sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(s)] before.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(after.sched_mp.spec_index(s)) == if s == before.ctn_mp.spec_index(before.thrd_mp.spec_index(peer).view().owning_ctn).view_rodata().view().sched_ptr {
                scheduler_shards_of(before.sched_mp.spec_index(s)).update(wake_cpu_id as int, scheduler_shards_of(before.sched_mp.spec_index(s))[wake_cpu_id as int].push(peer))
            } else { scheduler_shards_of(before.sched_mp.spec_index(s)) },
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let container = pre.thrd_mp[peer].owning_ctn;
            kernel_k_to_kernel_u(*after).ctn_mp == pre.ctn_mp.insert(container, ContainerU {
                run_queues: pre.ctn_mp[container].run_queues.update(wake_cpu_id as int, pre.ctn_mp[container].run_queues[wake_cpu_id as int].push(peer)), ..pre.ctn_mp[container]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_thread_projection_at(before, peer);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let container = pre.thrd_mp[peer].owning_ctn;
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp.insert(container, ContainerU {
        run_queues: pre.ctn_mp[container].run_queues.update(wake_cpu_id as int, pre.ctn_mp[container].run_queues[wake_cpu_id as int].push(peer)), ..pre.ctn_mp[container]
    }), p => {
        if before.ctn_mp.dom().contains(p) { kernel_container_projection_at(before, p); kernel_container_projection_at(after, p); }
        if before.ctn_mp.dom().contains(container) { kernel_container_projection_at(before, container); }
        reveal(container_thread_wf); reveal(container_scheduler_wf);
    });
}

/// The peer-scheduled transition projects to the thread map with the descriptor installed, `caller` unlocked, and `peer` scheduled on `wake_cpu_id`.
proof fn kernel_peer_scheduled_and_locks_released_implies_u_thread_map(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu_id: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
)
    requires
        after.cpu_regs.view().view() == before.cpu_regs.view().view(),
        after.cpu_fp.view().view() == before.cpu_fp.view().view(),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view(),
        forall|i: CpuId| #![trigger after.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) ==> (after.cpu_op.view().view()[i as int] is User) == (before.cpu_op.view().view()[i as int] is User),
        thread_cpu_wf(after.thrd_mp, after.cpu_arr),
        !(before.thrd_mp.spec_index(peer).view().state is RUNNING),
        !(before.thrd_mp.spec_index(peer).view().state is KILLED),
        !(before.thrd_mp.spec_index(peer).view().state is ZOMBIE),
        before.thrd_mp.dom().contains(caller),
        before.thrd_mp.dom().contains(peer),
        caller != peer,
        descriptor matches Some((receiver, index)) ==> (receiver == caller || receiver == peer) && edp_idx_valid(index),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] before.thrd_mp.dom().contains(t) ==> {
            &&& after.thrd_mp.spec_index(t).view().state == if t == peer { ThreadState::SCHEDULED { cpu_id: wake_cpu_id } } else { before.thrd_mp.spec_index(t).view().state }
            &&& after.thrd_mp.spec_index(t).view().caller == before.thrd_mp.spec_index(t).view().caller
            &&& after.thrd_mp.spec_index(t).view().callee == before.thrd_mp.spec_index(t).view().callee
            &&& after.thrd_mp.spec_index(t).view().owning_ctn == before.thrd_mp.spec_index(t).view().owning_ctn
            &&& after.thrd_mp.spec_index(t).view().owning_prc == before.thrd_mp.spec_index(t).view().owning_prc
            &&& after.thrd_mp.spec_index(t).view().last_cpu == before.thrd_mp.spec_index(t).view().last_cpu
            &&& after.thrd_mp.spec_index(t).view().quota_4k == before.thrd_mp.spec_index(t).view().quota_4k
            &&& after.thrd_mp.spec_index(t).view().quota_2m == before.thrd_mp.spec_index(t).view().quota_2m
            &&& after.thrd_mp.spec_index(t).view().quota_1g == before.thrd_mp.spec_index(t).view().quota_1g
            &&& after.thrd_mp.spec_index(t).view().edp_descriptors.view() == if descriptor is Some && t == descriptor->Some_0.0 {
                before.thrd_mp.spec_index(t).view().edp_descriptors.view().update(descriptor->Some_0.1 as int, Some(endpoint))
            } else { before.thrd_mp.spec_index(t).view().edp_descriptors.view() }
            &&& after.thrd_mp.spec_index(t).view().blocking_edp_ptr == if t == peer { None } else { before.thrd_mp.spec_index(t).view().blocking_edp_ptr }
            &&& after.thrd_mp.spec_index(t).view().ipc_payload == if t == peer { IpcPayload::Empty } else { before.thrd_mp.spec_index(t).view().ipc_payload }
            &&& after.thrd_mp.spec_index(t).view().pager_edp_idx == before.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& after.thrd_mp.spec_index(t).view().pending_ret == if t == peer { Some(result) } else { before.thrd_mp.spec_index(t).view().pending_ret }
            &&& after.thrd_mp.spec_index(t).view().trap_frame == before.thrd_mp.spec_index(t).view().trap_frame
            &&& after.thrd_mp.spec_index(t).view().uses_fp == before.thrd_mp.spec_index(t).view().uses_fp
            &&& after.thrd_mp.spec_index(t).view().fp_area == before.thrd_mp.spec_index(t).view().fp_area
            &&& t != caller ==> after.thrd_mp.spec_index(t).view().syscall_progress == before.thrd_mp.spec_index(t).view().syscall_progress
            &&& after.thrd_mp.spec_index(t).being_killed() == before.thrd_mp.spec_index(t).being_killed()
            &&& if t == caller || t == peer { after.thrd_mp.spec_index(t).locking_thread() is None }
                else { after.thrd_mp.spec_index(t).locking_thread() == before.thrd_mp.spec_index(t).locking_thread() }
        },
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let threads = match descriptor {
                Some((receiver, index)) => pre.thrd_mp.insert(receiver, ThreadU { edp_descriptors: pre.thrd_mp[receiver].edp_descriptors.update(index as int, Some(endpoint)), ..pre.thrd_mp[receiver] }),
                None => pre.thrd_mp,
            };
            kernel_k_to_kernel_u(*after).thrd_mp == threads.insert(caller, ThreadU {
                lock_state: LockStateU::Unlocked, syscall_progress: after.thrd_mp.spec_index(caller).view().syscall_progress.view(), ..threads[caller]
            }).insert(peer, ThreadU {
                lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id }, blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pending_ret: Some(result), ..threads[peer]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let threads = match descriptor {
        Some((receiver, index)) => pre.thrd_mp.insert(receiver, ThreadU { edp_descriptors: pre.thrd_mp[receiver].edp_descriptors.update(index as int, Some(endpoint)), ..pre.thrd_mp[receiver] }),
        None => pre.thrd_mp,
    };
    assert_maps_equal!(post.thrd_mp, threads.insert(caller, ThreadU {
        lock_state: LockStateU::Unlocked, syscall_progress: after.thrd_mp.spec_index(caller).view().syscall_progress.view(), ..threads[caller]
    }).insert(peer, ThreadU {
        lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu_id }, blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pending_ret: Some(result), ..threads[peer]
    }), t => {
        if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); } thread_cpu_wf_thread_at(after.thrd_mp, after.cpu_arr, t);
    });
}

} // verus!
