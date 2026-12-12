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
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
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
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks
            },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            post.it_mp.dom().contains(p) && pre.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).lock_state_u() == pre.it_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            post.thrd_mp.dom().contains(p) && pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).lock_state_u() == pre.thrd_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(p)]
            post.ep_mp.dom().contains(p) && pre.ep_mp.dom().contains(p) ==> post.ep_mp.spec_index(p).lock_state_u() == pre.ep_mp.spec_index(p).lock_state_u(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.lock_state_u() == pre.cpu_arr.spec_index(i).value.lock_state_u(),
    ensures
        kernel_k_to_kernel_u(*pre) == kernel_k_to_kernel_u(*post),
{ kernel_lock_states_unchanged_except_tables_of_implies_u_eq(pre, post, None); }

/// Unchanged non-lock fields and user-visible lock modes, except on the page table and IOMMU table of the zombie process
/// `zombie`, if any, which the projection hides, leave the complete projection unchanged.
pub proof fn kernel_lock_states_unchanged_except_tables_of_implies_u_eq(pre: &KernelK, post: &KernelK, zombie: Option<RwLockProcessPtr>)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        zombie is Some ==> post.prc_mp.dom().contains(zombie->Some_0),
        zombie is Some ==> post.prc_mp.spec_index(zombie->Some_0).view().zombie,
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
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
            post.pt_mp.dom().contains(p) && pre.pt_mp.dom().contains(p) && (zombie is Some ==> p != post.prc_mp.spec_index(zombie->Some_0).view().pagetable) ==> {
                &&& post.pt_mp.spec_index(p).lock_state_u() == pre.pt_mp.spec_index(p).lock_state_u()
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks
            },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            post.it_mp.dom().contains(p) && pre.it_mp.dom().contains(p) && (zombie is Some ==> Some(p) != post.prc_mp.spec_index(zombie->Some_0).view().iommu_table)
                ==> post.it_mp.spec_index(p).lock_state_u() == pre.it_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            post.thrd_mp.dom().contains(p) && pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).lock_state_u() == pre.thrd_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(p)]
            post.ep_mp.dom().contains(p) && pre.ep_mp.dom().contains(p) ==> post.ep_mp.spec_index(p).lock_state_u() == pre.ep_mp.spec_index(p).lock_state_u(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.lock_state_u() == pre.cpu_arr.spec_index(i).value.lock_state_u(),
    ensures
        kernel_k_to_kernel_u(*pre) == kernel_k_to_kernel_u(*post),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert(post.irt.view().user_view() == pre.irt.view().user_view() && post.dflt_pt == pre.dflt_pt && post.pci_bars == pre.pci_bars) by {
        reveal(IommuRootTable::user_view); reveal(kernel_cpu_process_thread_nonlock_fields_unchanged);
    };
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
    ensures kernel_k_to_kernel_u(*pre).cpu_array == kernel_k_to_kernel_u(*post).cpu_array,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_seqs_equal!(before.cpu_array == after.cpu_array, i => {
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
    ensures kernel_k_to_kernel_u(*pre).container_map == kernel_k_to_kernel_u(*post).container_map,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(before.container_map, after.container_map, p => {
        if pre.ctn_mp.dom().contains(p) { kernel_container_projection_at(pre, p); } if post.ctn_mp.dom().contains(p) { kernel_container_projection_at(post, p); }
        reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    });
}

/// Unchanged process, page-table, and IOMMU-table non-lock fields and lock modes, except on the tables of the zombie
/// process `zombie`, if any, leave the projected process map unchanged.
proof fn kernel_lock_states_unchanged_except_tables_of_implies_u_process_map(pre: &KernelK, post: &KernelK, zombie: Option<RwLockProcessPtr>)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        zombie is Some ==> post.prc_mp.dom().contains(zombie->Some_0),
        zombie is Some ==> post.prc_mp.spec_index(zombie->Some_0).view().zombie,
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            post.prc_mp.dom().contains(p) && pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).lock_state_u() == pre.prc_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            post.pt_mp.dom().contains(p) && pre.pt_mp.dom().contains(p) && (zombie is Some ==> p != post.prc_mp.spec_index(zombie->Some_0).view().pagetable) ==> {
                &&& post.pt_mp.spec_index(p).lock_state_u() == pre.pt_mp.spec_index(p).lock_state_u()
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks
            },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            post.it_mp.dom().contains(p) && pre.it_mp.dom().contains(p) && (zombie is Some ==> Some(p) != post.prc_mp.spec_index(zombie->Some_0).view().iommu_table)
                ==> post.it_mp.spec_index(p).lock_state_u() == pre.it_mp.spec_index(p).lock_state_u(),
    ensures kernel_k_to_kernel_u(*pre).process_map == kernel_k_to_kernel_u(*post).process_map,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(before.process_map, after.process_map, p => {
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
    ensures kernel_k_to_kernel_u(*pre).thread_map == kernel_k_to_kernel_u(*post).thread_map,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(before.thread_map, after.thread_map, p => {
        if pre.thrd_mp.dom().contains(p) { kernel_thread_projection_at(pre, p); } if post.thrd_mp.dom().contains(p) { kernel_thread_projection_at(post, p); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
    });
}

/// Unchanged endpoint non-lock fields and lock modes leave the projected endpoint map unchanged.
proof fn kernel_lock_states_unchanged_implies_u_endpoint_map(pre: &KernelK, post: &KernelK)
    requires
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
        forall|p: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(p)]
            post.ep_mp.dom().contains(p) && pre.ep_mp.dom().contains(p) ==> post.ep_mp.spec_index(p).lock_state_u() == pre.ep_mp.spec_index(p).lock_state_u(),
    ensures kernel_k_to_kernel_u(*pre).endpoint_map == kernel_k_to_kernel_u(*post).endpoint_map,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(before.endpoint_map, after.endpoint_map, p => {
        if pre.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
        reveal(kernel_endpoint_nonlock_fields_unchanged);
    });
}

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
    let cpu = pre_u.cpu_array[cpu_id as int];
    let container = pre_u.container_map.spec_index(cpu.owning_container);
    let next = pre_u.thread_map.spec_index(next_thread);
    let run_queue = container.scheduler[cpu_id as int];
    let requeued = match cpu.current_thread {
        Some(prev) => pre_u.thread_map.insert(prev, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, error_code: None, ..pre_u.thread_map.spec_index(prev)
        }),
        None => pre_u.thread_map,
    };
    assert({
        &&& index_valid(NUM_CPUS, cpu_id)
        &&& !(cpu.state is Off)
        &&& pre_u.container_map.dom().contains(cpu.owning_container)
        &&& run_queue.len() > 0
        &&& run_queue[0] == next_thread
        &&& pre_u.thread_map.dom().contains(next_thread)
        &&& !next.killed
        &&& next.state is SCHEDULED
        &&& next.owning_container == cpu.owning_container
        &&& pre_u.process_map.dom().contains(next.owning_proc)
        &&& cpu.current_thread != Some(next_thread)
        &&& cpu.current_process is Some == cpu.current_thread is Some
        &&& (cpu.current_thread is Some ==> {
            let prev = pre_u.thread_map.spec_index(cpu.current_thread.unwrap());
            &&& pre_u.thread_map.dom().contains(cpu.current_thread.unwrap())
            &&& !prev.killed
            &&& prev.state == (ThreadState::RUNNING { cpu_id })
            &&& prev.owning_proc == cpu.current_process.unwrap()
            &&& pre_u.process_map.dom().contains(cpu.current_process.unwrap())
            &&& !pre_u.process_map.spec_index(cpu.current_process.unwrap()).killed
        })
        &&& flushed_pcid matches Some(pcid) ==> pcid == pre_u.process_map.spec_index(next.owning_proc).pcid && cpu.current_process != Some(next.owning_proc)
    }) by {
        reveal(kernel_context_switch_fields); kernel_cpu_user_projection_at(pre, cpu_id);
        if pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_container) { kernel_container_user_projection_at(pre, pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_container); }
        if pre.thrd_mp.dom().contains(next_thread) { kernel_thread_user_projection_at(pre, next_thread); }
        if pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(next_thread).view().owning_proc) { kernel_process_user_projection_at(pre, pre.thrd_mp.spec_index(next_thread).view().owning_proc); }
        if let Some(t) = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } }
        if let Some(p) = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_process { if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } }
    };
    kernel_context_switch_fields_implies_u_cpu_array(pre, post, cpu_id, next_thread, flushed_pcid);
    kernel_context_switch_fields_implies_u_thread_map(pre, post, cpu_id, next_thread, flushed_pcid);
    kernel_context_switch_fields_implies_u_process_map(pre, post, cpu_id, next_thread, flushed_pcid);
    kernel_context_switch_fields_implies_u_container_map(pre, post, cpu_id, next_thread, flushed_pcid);
    assert(post_u == (KernelU {
        cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU {
            state: CpuState::Running, op: CpuOpState::Trap, current_process: Some(next.owning_proc), current_thread: Some(next_thread), ..cpu
        }),
        container_map: pre_u.container_map.insert(cpu.owning_container, ContainerU {
            scheduler: container.scheduler.update(cpu_id as int, match cpu.current_thread { Some(prev) => run_queue.skip(1).push(prev), None => run_queue.skip(1) }),
            ..container
        }),
        thread_map: requeued.insert(next_thread, ThreadU { state: ThreadState::RUNNING { cpu_id }, last_cpu: cpu_id, error_code: None, ..next }),
        cpu_tlb: match flushed_pcid {
            Some(pcid) => pre_u.cpu_tlb.insert((cpu_id, pcid), post_u.cpu_tlb[(cpu_id, pcid)]),
            None => pre_u.cpu_tlb,
        },
        ..pre_u
    })) by {
        reveal(kernel_context_switch_fields); reveal(kernel_endpoint_nonlock_fields_unchanged);
        assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(IommuRootTable::user_view); };
        assert_maps_equal!(post_u.endpoint_map, pre_u.endpoint_map, e => { if pre.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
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
            let cpu = pre_u.cpu_array[cpu_id as int];
            post_u.cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU {
                state: CpuState::Running, op: CpuOpState::Trap, current_process: Some(pre_u.thread_map.spec_index(next_thread).owning_proc), current_thread: Some(next_thread), ..cpu
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_context_switch_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(next_thread) { kernel_thread_user_projection_at(pre, next_thread); } if index_valid(NUM_CPUS, cpu_id) { kernel_cpu_user_projection_at(pre, cpu_id); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let cpu = pre_u.cpu_array[cpu_id as int];
    assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU {
        state: CpuState::Running, op: CpuOpState::Trap, current_process: Some(pre_u.thread_map.spec_index(next_thread).owning_proc), current_thread: Some(next_thread), ..cpu
    }), i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
}

/// The context-switch fields project to the thread map with the previous thread requeued and `next_thread` running.
proof fn kernel_context_switch_fields_implies_u_thread_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, next_thread: RwLockThreadPtr, flushed_pcid: Option<Pcid>)
    requires
        kernel_context_switch_fields(pre, post, cpu_id, next_thread, flushed_pcid),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let next = pre_u.thread_map.spec_index(next_thread);
            let requeued = match pre_u.cpu_array[cpu_id as int].current_thread {
                Some(prev) => pre_u.thread_map.insert(prev, ThreadU {
                    state: ThreadState::SCHEDULED { cpu_id }, error_code: None, ..pre_u.thread_map.spec_index(prev)
                }),
                None => pre_u.thread_map,
            };
            post_u.thread_map == requeued.insert(next_thread, ThreadU { state: ThreadState::RUNNING { cpu_id }, last_cpu: cpu_id, error_code: None, ..next })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_context_switch_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_user_projection_at(pre, cpu_id); if pre.thrd_mp.dom().contains(next_thread) { kernel_thread_user_projection_at(pre, next_thread); }
    if let Some(prev) = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread { if pre.thrd_mp.dom().contains(prev) { kernel_thread_user_projection_at(pre, prev); } }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let next = pre_u.thread_map.spec_index(next_thread);
    let requeued = match pre_u.cpu_array[cpu_id as int].current_thread {
        Some(prev) => pre_u.thread_map.insert(prev, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, error_code: None, ..pre_u.thread_map.spec_index(prev)
        }),
        None => pre_u.thread_map,
    };
    assert_maps_equal!(post_u.thread_map, requeued.insert(next_thread, ThreadU {
        state: ThreadState::RUNNING { cpu_id }, last_cpu: cpu_id, error_code: None, ..next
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
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_context_switch_fields(pre, post, cpu_id, next_thread, flushed_pcid),
    ensures kernel_k_to_kernel_u_unfolded(*post).process_map == kernel_k_to_kernel_u_unfolded(*pre).process_map,
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_context_switch_fields); reveal(kernel_process_nonlock_fields_unchanged); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_maps_equal!(post_u.process_map, pre_u.process_map, p => {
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
            let cpu = pre_u.cpu_array[cpu_id as int];
            let container = pre_u.container_map.spec_index(cpu.owning_container);
            let run_queue = container.scheduler[cpu_id as int];
            post_u.container_map == pre_u.container_map.insert(cpu.owning_container, ContainerU {
                scheduler: container.scheduler.update(cpu_id as int, match cpu.current_thread { Some(prev) => run_queue.skip(1).push(prev), None => run_queue.skip(1) }),
                ..container
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_context_switch_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_user_projection_at(pre, cpu_id);
    if pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_container) { kernel_container_user_projection_at(pre, pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_container); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let cpu = pre_u.cpu_array[cpu_id as int];
    let container = pre_u.container_map.spec_index(cpu.owning_container);
    let run_queue = container.scheduler[cpu_id as int];
    let new_c = ContainerU {
        scheduler: container.scheduler.update(cpu_id as int, match cpu.current_thread { Some(prev) => run_queue.skip(1).push(prev), None => run_queue.skip(1) }),
        ..container
    };
    assert(post_u.container_map[cpu.owning_container] == new_c) by { kernel_container_user_projection_at(post, cpu.owning_container); reveal(container_scheduler_wf); };
    assert_maps_equal!(post_u.container_map, pre_u.container_map.insert(cpu.owning_container, new_c), c => {
        if pre.ctn_mp.dom().contains(c) && c != cpu.owning_container {
            kernel_container_user_projection_at(pre, c); kernel_container_user_projection_at(post, c); reveal(container_scheduler_wf);
        }
    });
}

pub(super) proof fn kernel_rebalance_pull_fields_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, victim: CpuId, thread: RwLockThreadPtr)
    requires
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        kernel_rebalance_pull_fields(pre, post, cpu_id, victim, thread),
    ensures
        kernel_u_rebalance_pull_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, victim, thread),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_rebalance_pull_changed); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(kernel_u_rebalance_pull_changed(pre_u, post_u, cpu_id, victim, thread)) by {
        reveal(kernel_rebalance_pull_fields); kernel_cpu_user_projection_at(pre, cpu_id); kernel_cpu_user_projection_at(pre, victim);
        if pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_container) { kernel_container_user_projection_at(pre, pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_container); }
        if pre.thrd_mp.dom().contains(thread) { kernel_thread_user_projection_at(pre, thread); }
        let cpu = pre_u.cpu_array[cpu_id as int];
        let container = pre_u.container_map.spec_index(cpu.owning_container);
        let queues = container.scheduler;
        assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
        assert(post_u.endpoint_map == pre_u.endpoint_map && post_u.process_map == pre_u.process_map) by {
            reveal(kernel_k_to_kernel_u); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post); kernel_process_maps_unchanged_implies_u_process_map(pre, post);
        };
        assert_maps_equal!(post_u.container_map, pre_u.container_map.insert(cpu.owning_container, ContainerU {
            scheduler: queues.update(victim as int, queues[victim as int].skip(1)).update(cpu_id as int, queues[cpu_id as int].push(thread)), ..container
        }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } reveal(container_scheduler_wf); });
        assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(thread, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, ..pre_u.thread_map.spec_index(thread)
        }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    };
}

pub(super) proof fn kernel_rebalance_orphan_pull_fields_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, victim: CpuId, thread: RwLockThreadPtr)
    requires
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        kernel_rebalance_orphan_pull_fields(pre, post, cpu_id, victim, thread),
    ensures
        kernel_u_rebalance_orphan_pull_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, victim, thread),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_rebalance_orphan_pull_changed); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(kernel_u_rebalance_orphan_pull_changed(pre_u, post_u, cpu_id, victim, thread)) by {
        reveal(kernel_rebalance_orphan_pull_fields); kernel_cpu_user_projection_at(pre, cpu_id); kernel_cpu_user_projection_at(pre, victim);
        if pre.ctn_mp.dom().contains(pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_container) { kernel_container_user_projection_at(pre, pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_container); }
        if pre.thrd_mp.dom().contains(thread) { kernel_thread_user_projection_at(pre, thread); }
        let cpu = pre_u.cpu_array[cpu_id as int];
        let container = pre_u.container_map.spec_index(cpu.owning_container);
        let queues = container.scheduler;
        assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
        assert(post_u.endpoint_map == pre_u.endpoint_map && post_u.process_map == pre_u.process_map) by {
            reveal(kernel_k_to_kernel_u); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post); kernel_process_maps_unchanged_implies_u_process_map(pre, post);
        };
        assert_maps_equal!(post_u.container_map, pre_u.container_map.insert(cpu.owning_container, ContainerU {
            scheduler: queues.update(victim as int, queues[victim as int].skip(1)).update(cpu_id as int, queues[cpu_id as int].push(thread)), ..container
        }), c => {
            if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); }
            if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); container_cpu_set_wf_container_at(post.ctn_mp, post.cpu_set_mp, c); }
            reveal(container_scheduler_wf);
        });
        assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(thread, ThreadU {
            state: ThreadState::SCHEDULED { cpu_id }, ..pre_u.thread_map.spec_index(thread)
        }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    };
}

/// Write-locking or unlocking a process's page table and IOMMU table, changing the root table and the IOTLB, replacing
/// one thread's progress, and changing the process's K-only state changes exactly those parts of the complete projection.
pub proof fn kernel_process_tables_lock_state_and_progress_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, process: RwLockProcessPtr, pagetable: RwLockPageTableRoot, thread: RwLockThreadPtr, lock: bool,
)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        typed_lock_maps_aligned(post, lctx),
        pre.prc_mp.dom().contains(process),
        !pre.prc_mp.spec_index(process).view().zombie,
        pre.prc_mp.spec_index(process).view().pagetable == pagetable,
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
            &&& Some(p) != pre.prc_mp.spec_index(process).view().iommu_table ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
        },
        pre.prc_mp.spec_index(process).view().iommu_table is Some && lock
            ==> typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), pre.prc_mp.spec_index(process).view().iommu_table->Some_0, TypedLockMode::Write),
        pre.prc_mp.spec_index(process).view().iommu_table is Some && !lock ==> post.it_mp.spec_index(pre.prc_mp.spec_index(process).view().iommu_table->Some_0).locking_thread() is None,
        pre.thrd_mp.dom().contains(thread),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thread),
        post.thrd_mp.spec_index(thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress, exited: post.thrd_mp.spec_index(thread).view().exited, ..pre.thrd_mp.spec_index(thread).view() }),
        post.thrd_mp.spec_index(thread).locking_thread() == pre.thrd_mp.spec_index(thread).locking_thread(),
        post.thrd_mp.spec_index(thread).being_killed() == pre.thrd_mp.spec_index(thread).being_killed(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let process_u = a.process_map[process];
            let state = if lock { LockStateU::WriteLocked { writer: lctx.cpu_id() } } else { LockStateU::Unlocked };
            &&& a.thread_map.dom().contains(thread)
            &&& a.process_map.dom().contains(process)
            &&& process_u.pagetable is Some
            &&& (process_u.iommu_table is Some) == (pre.prc_mp.spec_index(process).view().iommu_table is Some)
            &&& a.iommu_root_table == pre.irt.view().user_view()
            &&& a.iommu_tlb == pre.iommu_tlb.view()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                thread_map: a.thread_map.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thread_map[thread] }),
                process_map: a.process_map.insert(process, ProcessU {
                    pagetable: Some(PageTableU { lock_state: state, ..process_u.pagetable->Some_0 }),
                    iommu_table: match process_u.iommu_table { Some(t) => Some(PageTableU { lock_state: state, ..t }), None => None },
                    ..process_u
                }),
                iommu_root_table: post.irt.view().user_view(),
                iommu_tlb: post.iommu_tlb.view(),
                ..a
            })
        }),
{
    if lock {
        post.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
        if pre.prc_mp.spec_index(process).view().iommu_table is Some {
            post.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), pre.prc_mp.spec_index(process).view().iommu_table->Some_0);
        }
    }
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_thread_projection_at(pre, thread); kernel_process_projection_at(pre, process);
    kernel_thread_progress_changed_implies_u_thread_map(pre, post, thread);
    kernel_process_tables_lock_state_changed_implies_u_process_map(pre, post, process, pagetable, lock, lctx.cpu_id());
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

pub proof fn kernel_restored_locks_implies_u_eq(pre: &KernelK, post: &KernelK, cpu: CpuId, container: Option<RwLockContainerPtr>,
    process: Option<RwLockProcessPtr>, thread: Option<RwLockThreadPtr>, endpoint: Option<RwLockEndpointPtr>, table: Option<RwLockPageTableRoot>)
    requires
        post.inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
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
            pre.pt_mp.dom().contains(p) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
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
                &&& post.ep_mp.unchanged_except(&pre.ep_mp, p)
                &&& post.ep_mp.spec_index(p).lock_state_u() == pre.ep_mp.spec_index(p).lock_state_u()
            },
            None => post.ep_mp == pre.ep_mp,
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

pub proof fn kernel_container_root_published_implies_u_step(
    before: &KernelK, after: &KernelK, parent: RwLockContainerPtr, child: RwLockContainerPtr, process: RwLockProcessPtr, thread: RwLockThreadPtr,
    transfer_cpu: CpuId, funding: usize, process_quota: usize, moved: Set<PagePtr>, thread_page: PagePtr, pcid_allocator: RwLockPcidAllocatorPtr,
    progress: Option<SyscallProgress>, cpu_id: CpuId,
)
    requires
        before.inv(),
        before.ctn_mp.dom().contains(parent),
        !before.ctn_mp.dom().contains(child),
        !before.prc_mp.dom().contains(process),
        index_valid(NUM_CPUS, transfer_cpu),
        before.cpu_arr.spec_index(transfer_cpu).value.view().view().state is Off,
        before.cpu_arr.spec_index(transfer_cpu).value.view().view().owning_container == parent,
        kernel_cpu_nonlock_fields_unchanged(before.cpu_arr, after.cpu_arr),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        after.cpu_regs.view().view() == before.cpu_regs.view().view(),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view(),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        after.cpu_arr.spec_index(transfer_cpu).value.wlocked_by_thread(cpu_id),
        forall|i: CpuId| #![trigger after.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != transfer_cpu ==>
            after.cpu_arr.spec_index(i).value.locking_thread() == before.cpu_arr.spec_index(i).value.locking_thread(),
        after.ep_mp == before.ep_mp,
        after.it_mp == before.it_mp,
        after.irt == before.irt,
        after.cpu_tlb == before.cpu_tlb,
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
        after.thrd_mp.spec_index(thread).view().owning_container == before.thrd_mp.spec_index(thread).view().owning_container,
        after.thrd_mp.spec_index(thread).view().owning_proc == before.thrd_mp.spec_index(thread).view().owning_proc,
        after.thrd_mp.spec_index(thread).view().last_cpu == before.thrd_mp.spec_index(thread).view().last_cpu,
        after.thrd_mp.spec_index(thread).view().quota_4k == before.thrd_mp.spec_index(thread).view().quota_4k - 8 - funding,
        after.thrd_mp.spec_index(thread).view().quota_2m == before.thrd_mp.spec_index(thread).view().quota_2m - 2,
        after.thrd_mp.spec_index(thread).view().quota_1g == before.thrd_mp.spec_index(thread).view().quota_1g,
        after.thrd_mp.spec_index(thread).view().endpoint_descriptors.view() == before.thrd_mp.spec_index(thread).view().endpoint_descriptors.view(),
        after.thrd_mp.spec_index(thread).view().blocking_endpoint_ptr == before.thrd_mp.spec_index(thread).view().blocking_endpoint_ptr,
        after.thrd_mp.spec_index(thread).view().ipc_payload == before.thrd_mp.spec_index(thread).view().ipc_payload,
        after.thrd_mp.spec_index(thread).view().pager_endpoint_index == before.thrd_mp.spec_index(thread).view().pager_endpoint_index,
        after.thrd_mp.spec_index(thread).view().error_code == before.thrd_mp.spec_index(thread).view().error_code,
        after.thrd_mp.spec_index(thread).view().trap_frame == before.thrd_mp.spec_index(thread).view().trap_frame,
        after.thrd_mp.spec_index(thread).view().syscall_progress.view() == progress,
        after.ctn_mp.dom() == before.ctn_mp.dom().insert(child),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)] before.ctn_mp.dom().contains(c) ==> {
            &&& after.ctn_mp.spec_index(c).view_rodata() == before.ctn_mp.spec_index(c).view_rodata()
            &&& after.ctn_mp.spec_index(c).view().uppertree_seq == before.ctn_mp.spec_index(c).view().uppertree_seq
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_threads == before.ctn_mp.spec_index(c).view_ghost().owned_threads
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_processes == before.ctn_mp.spec_index(c).view_ghost().owned_processes
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_endpoints == before.ctn_mp.spec_index(c).view_ghost().owned_endpoints
            &&& after.ctn_mp.spec_index(c).view_ghost().subtree_set.view() == if before.ctn_mp.spec_index(parent).view().uppertree_seq.view().push(parent).contains(c) {
                before.ctn_mp.spec_index(c).view_ghost().subtree_set.view().insert(child)
            } else { before.ctn_mp.spec_index(c).view_ghost().subtree_set.view() }
            &&& after.ctn_mp.spec_index(c).view() == (Container { children: after.ctn_mp.spec_index(c).view().children,
                owned_pages: after.ctn_mp.spec_index(c).view().owned_pages, ..before.ctn_mp.spec_index(c).view() })
            &&& after.ctn_mp.spec_index(c).view().children.view() == if c == parent { before.ctn_mp.spec_index(c).view().children.view().push(child) } else { before.ctn_mp.spec_index(c).view().children.view() }
            &&& c != parent ==> after.ctn_mp.spec_index(c).view().owned_pages == before.ctn_mp.spec_index(c).view().owned_pages
            &&& after.ctn_mp.spec_index(c).locking_thread() == before.ctn_mp.spec_index(c).locking_thread()
            &&& after.ctn_mp.spec_index(c).write_owner_u() == before.ctn_mp.spec_index(c).write_owner_u()
            &&& after.ctn_mp.spec_index(c).being_killed() == before.ctn_mp.spec_index(c).being_killed()
        },
        after.ctn_mp.spec_index(parent).view().owned_pages.view().subset_of(before.ctn_mp.spec_index(parent).view().owned_pages.view()),
        moved.subset_of(before.ctn_mp.spec_index(parent).view().owned_pages.view()),
        after.ctn_mp.spec_index(parent).view().owned_pages.view() == before.ctn_mp.spec_index(parent).view().owned_pages.view().difference(moved),
        after.ctn_mp.spec_index(parent).view().owned_pages.view().contains(thread_page),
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
        after.ctn_mp.spec_index(child).view().root_process == process,
        after.ctn_mp.spec_index(child).view_ghost().owned_processes.view() == set![process],
        after.ctn_mp.spec_index(child).view_ghost().owned_threads.view().is_empty(),
        after.ctn_mp.spec_index(child).view_ghost().owned_endpoints.view().is_empty(),
        after.ctn_mp.spec_index(child).view().owned_pages.view() == moved,
        after.ctn_mp.spec_index(child).view_rodata().view().parent == Some(parent),
        after.ctn_mp.spec_index(child).view_rodata().view().depth == before.ctn_mp.spec_index(parent).view_rodata().view().depth + 1,
        scheduler_shards_of(after.sched_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().scheduler)) == Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
        after.ctn_mp.spec_index(child).view_rodata().view().pcid_allocator == pcid_allocator,
        after.pcid_allc_mp.spec_index(pcid_allocator).locking_thread() is None,
        after.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.spec_index(1usize) == 1,
        forall|pcid: Pcid| #![trigger after.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.spec_index(pcid)]
            pcid_valid(pcid) && pcid != 1usize ==> after.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.spec_index(pcid) == 0,
        after.allc_4k_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allocator_ptr_4k).quota.view().view() == funding - process_quota,
        after.allc_2m_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allocator_ptr_2m).quota.view().view() == 0,
        after.allc_1g_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allocator_ptr_1g).quota.view().view() == 0,
        forall|p: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(p)] before.sched_mp.dom().contains(p) ==>
            scheduler_shards_of(after.sched_mp.spec_index(p)) == scheduler_shards_of(before.sched_mp.spec_index(p)),
        forall|p: RwLockPcidAllocatorPtr| #![trigger after.pcid_allc_mp.spec_index(p)] before.pcid_allc_mp.dom().contains(p) ==>
            after.pcid_allc_mp.spec_index(p).view().ref_counters.view() == before.pcid_allc_mp.spec_index(p).view().ref_counters.view()
            && after.pcid_allc_mp.spec_index(p).locking_thread() == before.pcid_allc_mp.spec_index(p).locking_thread(),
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
        after.prc_mp.spec_index(process).view().iommu_table is None,
        after.prc_mp.spec_index(process).view().quota_4k == process_quota,
        after.prc_mp.spec_index(process).view().quota_2m == 0,
        after.prc_mp.spec_index(process).view().quota_1g == 0,
        after.prc_mp.spec_index(process).view_rodata().view().parent is None,
        after.prc_mp.spec_index(process).view_rodata().view().owning_container == child,
        after.prc_mp.spec_index(process).view_rodata().view().depth == 0,
        after.prc_mp.spec_index(process).view_rodata().view().pcid == 1usize,
        after.prc_mp.spec_index(process).view().children.view().len() == 0,
        after.prc_mp.spec_index(process).view().owned_threads.view().len() == 0,
        after.prc_mp.spec_index(process).view().uppertree_seq.view().len() == 0,
        after.prc_mp.spec_index(process).view_ghost().subtree_set.view().is_empty(),
        before.pt_mp.dom().subset_of(after.pt_mp.dom()),
        forall|p: RwLockPageTableRoot| #![trigger after.pt_mp.spec_index(p)] before.pt_mp.dom().contains(p)
            ==> after.pt_mp.spec_index(p) == before.pt_mp.spec_index(p) && after.pt_lower.view().spec_index(p) == before.pt_lower.view().spec_index(p),
        after.pt_mp.dom().contains(after.prc_mp.spec_index(process).view().pagetable),
        after.pt_mp.spec_index(after.prc_mp.spec_index(process).view().pagetable).wlocked_by_thread(cpu_id),
        whole_pagetable(after.pt_mp, after.pt_lower.view(), after.prc_mp.spec_index(process).view().pagetable).is_empty(),
        after.pt_mp.spec_index(after.prc_mp.spec_index(process).view().pagetable).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
    ensures
        kernel_k_to_kernel_u(*before).thread_map.dom().contains(thread),
        kernel_k_to_kernel_u(*before).thread_map[thread].syscall_progress == before.thrd_mp.spec_index(thread).view().syscall_progress.view(),
        kernel_u_container_root_published(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), parent, child, process, thread, transfer_cpu, funding, process_quota, moved, thread_page, progress, cpu_id),
{
    reveal(kernel_u_container_root_published);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_thread_projection_at(before, thread); kernel_cpu_projection_at(before, transfer_cpu);
    kernel_container_root_published_implies_u_cpu_array(before, after, transfer_cpu, cpu_id);
    kernel_container_root_published_implies_u_thread_map(before, after, thread, funding, progress);
    kernel_container_root_published_implies_u_process_map(before, after, child, process, process_quota, cpu_id); kernel_process_projection_at(after, process);
    kernel_container_root_published_implies_u_container_map(before, after, parent, child, process, funding, process_quota, moved, thread_page, pcid_allocator, cpu_id);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// Publishing a container root projects to the cpu array with only `transfer_cpu` write-locked.
proof fn kernel_container_root_published_implies_u_cpu_array(before: &KernelK, after: &KernelK, transfer_cpu: CpuId, cpu_id: CpuId)
    requires
        index_valid(NUM_CPUS, transfer_cpu),
        kernel_cpu_nonlock_fields_unchanged(before.cpu_arr, after.cpu_arr),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        after.cpu_arr.spec_index(transfer_cpu).value.wlocked_by_thread(cpu_id),
        forall|i: CpuId| #![trigger after.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != transfer_cpu ==>
            after.cpu_arr.spec_index(i).value.locking_thread() == before.cpu_arr.spec_index(i).value.locking_thread(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).cpu_array == pre.cpu_array.update(transfer_cpu as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.cpu_array[transfer_cpu as int] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); reveal(kernel_cpu_nonlock_fields_unchanged);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_seqs_equal!(post.cpu_array == pre.cpu_array.update(transfer_cpu as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.cpu_array[transfer_cpu as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
    });
}

/// Publishing a container root projects to the thread map with only `thread` charged the funding and given `progress`.
proof fn kernel_container_root_published_implies_u_thread_map(before: &KernelK, after: &KernelK, thread: RwLockThreadPtr, funding: usize, progress: Option<SyscallProgress>)
    requires
        after.cpu_regs.view().view() == before.cpu_regs.view().view(),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view(),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        before.thrd_mp.spec_index(thread).view().quota_4k >= 8 + funding,
        after.thrd_mp.unchanged_except(&before.thrd_mp, thread),
        after.thrd_mp.spec_index(thread).being_killed() == before.thrd_mp.spec_index(thread).being_killed(),
        after.thrd_mp.spec_index(thread).locking_thread() == before.thrd_mp.spec_index(thread).locking_thread(),
        after.thrd_mp.spec_index(thread).view().state == before.thrd_mp.spec_index(thread).view().state,
        after.thrd_mp.spec_index(thread).view().caller == before.thrd_mp.spec_index(thread).view().caller,
        after.thrd_mp.spec_index(thread).view().callee == before.thrd_mp.spec_index(thread).view().callee,
        after.thrd_mp.spec_index(thread).view().owning_container == before.thrd_mp.spec_index(thread).view().owning_container,
        after.thrd_mp.spec_index(thread).view().owning_proc == before.thrd_mp.spec_index(thread).view().owning_proc,
        after.thrd_mp.spec_index(thread).view().last_cpu == before.thrd_mp.spec_index(thread).view().last_cpu,
        after.thrd_mp.spec_index(thread).view().quota_4k == before.thrd_mp.spec_index(thread).view().quota_4k - 8 - funding,
        after.thrd_mp.spec_index(thread).view().quota_2m == before.thrd_mp.spec_index(thread).view().quota_2m - 2,
        after.thrd_mp.spec_index(thread).view().quota_1g == before.thrd_mp.spec_index(thread).view().quota_1g,
        after.thrd_mp.spec_index(thread).view().endpoint_descriptors.view() == before.thrd_mp.spec_index(thread).view().endpoint_descriptors.view(),
        after.thrd_mp.spec_index(thread).view().blocking_endpoint_ptr == before.thrd_mp.spec_index(thread).view().blocking_endpoint_ptr,
        after.thrd_mp.spec_index(thread).view().ipc_payload == before.thrd_mp.spec_index(thread).view().ipc_payload,
        after.thrd_mp.spec_index(thread).view().pager_endpoint_index == before.thrd_mp.spec_index(thread).view().pager_endpoint_index,
        after.thrd_mp.spec_index(thread).view().error_code == before.thrd_mp.spec_index(thread).view().error_code,
        after.thrd_mp.spec_index(thread).view().trap_frame == before.thrd_mp.spec_index(thread).view().trap_frame,
        after.thrd_mp.spec_index(thread).view().syscall_progress.view() == progress,
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).thread_map == pre.thread_map.insert(thread, ThreadU {
                quota_4k: (pre.thread_map[thread].quota_4k - 8 - funding) as usize, quota_2m: (pre.thread_map[thread].quota_2m - 2) as usize,
                syscall_progress: progress, ..pre.thread_map[thread]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.thread_map, pre.thread_map.insert(thread, ThreadU {
        quota_4k: (pre.thread_map[thread].quota_4k - 8 - funding) as usize, quota_2m: (pre.thread_map[thread].quota_2m - 2) as usize,
        syscall_progress: progress, ..pre.thread_map[thread]
    }), t => { if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); } });
}

/// Publishing a container root projects to the process map with only the new write-locked root `process` added.
proof fn kernel_container_root_published_implies_u_process_map(before: &KernelK, after: &KernelK, child: RwLockContainerPtr, process: RwLockProcessPtr, process_quota: usize, cpu_id: CpuId)
    requires
        process_pagetable_wf(before.prc_mp, before.pt_mp),
        !before.prc_mp.dom().contains(process),
        after.it_mp == before.it_mp,
        after.prc_mp.dom() == before.prc_mp.dom().insert(process),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) ==> after.prc_mp.spec_index(p) == before.prc_mp.spec_index(p),
        after.prc_mp.spec_index(process).wlocked_by_thread(cpu_id),
        !after.prc_mp.spec_index(process).being_killed(),
        !after.prc_mp.spec_index(process).view().zombie,
        after.prc_mp.spec_index(process).view().iommu_table is None,
        after.prc_mp.spec_index(process).view().quota_4k == process_quota,
        after.prc_mp.spec_index(process).view().quota_2m == 0,
        after.prc_mp.spec_index(process).view().quota_1g == 0,
        after.prc_mp.spec_index(process).view_rodata().view().parent is None,
        after.prc_mp.spec_index(process).view_rodata().view().owning_container == child,
        after.prc_mp.spec_index(process).view_rodata().view().depth == 0,
        after.prc_mp.spec_index(process).view().children.view().len() == 0,
        after.prc_mp.spec_index(process).view().owned_threads.view().len() == 0,
        after.prc_mp.spec_index(process).view().uppertree_seq.view().len() == 0,
        after.prc_mp.spec_index(process).view_ghost().subtree_set.view().is_empty(),
        before.pt_mp.dom().subset_of(after.pt_mp.dom()),
        forall|p: RwLockPageTableRoot| #![trigger after.pt_mp.spec_index(p)] before.pt_mp.dom().contains(p)
            ==> after.pt_mp.spec_index(p) == before.pt_mp.spec_index(p) && after.pt_lower.view().spec_index(p) == before.pt_lower.view().spec_index(p),
        after.pt_mp.dom().contains(after.prc_mp.spec_index(process).view().pagetable),
        after.pt_mp.spec_index(after.prc_mp.spec_index(process).view().pagetable).wlocked_by_thread(cpu_id),
        whole_pagetable(after.pt_mp, after.pt_lower.view(), after.prc_mp.spec_index(process).view().pagetable).is_empty(),
        after.pt_mp.spec_index(after.prc_mp.spec_index(process).view().pagetable).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            post.process_map == pre.process_map.insert(process, ProcessU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false,
                pagetable: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
                    mapping_1g: Map::empty(), pagetable_window_locks: Map::empty(), pci_functions: Map::empty() }),
                iommu_table: None, pcid: post.process_map[process].pcid, owning_container: child, quota_4k: process_quota, quota_2m: 0, quota_1g: 0,
                parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_threads: Seq::empty(), killed: false,
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_process_projection_at(after, process);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.process_map[process].pagetable->Some_0.mapping_1g, Map::empty());
    assert_maps_equal!(post.process_map[process].pagetable->Some_0.pci_functions, Map::empty());
    assert_seqs_equal!(post.process_map[process].children == Seq::empty());
    assert_seqs_equal!(post.process_map[process].uppertree_seq == Seq::empty());
    assert_seqs_equal!(post.process_map[process].owned_threads == Seq::empty());
    assert_maps_equal!(post.process_map, pre.process_map.insert(process, ProcessU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, zombie: false,
        pagetable: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, did: None, mapping_4k: Map::empty(), mapping_2m: Map::empty(),
            mapping_1g: Map::empty(), pagetable_window_locks: Map::empty(), pci_functions: Map::empty() }),
        iommu_table: None, pcid: post.process_map[process].pcid, owning_container: child, quota_4k: process_quota, quota_2m: 0, quota_1g: 0,
        parent: None, children: Seq::empty(), depth: 0, uppertree_seq: Seq::empty(), subtree_set: Set::empty(), owned_threads: Seq::empty(), killed: false,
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
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_threads == before.ctn_mp.spec_index(c).view_ghost().owned_threads
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_processes == before.ctn_mp.spec_index(c).view_ghost().owned_processes
            &&& after.ctn_mp.spec_index(c).view_ghost().owned_endpoints == before.ctn_mp.spec_index(c).view_ghost().owned_endpoints
            &&& after.ctn_mp.spec_index(c).view_ghost().subtree_set.view() == if before.ctn_mp.spec_index(parent).view().uppertree_seq.view().push(parent).contains(c) {
                before.ctn_mp.spec_index(c).view_ghost().subtree_set.view().insert(child)
            } else { before.ctn_mp.spec_index(c).view_ghost().subtree_set.view() }
            &&& after.ctn_mp.spec_index(c).view() == (Container { children: after.ctn_mp.spec_index(c).view().children,
                owned_pages: after.ctn_mp.spec_index(c).view().owned_pages, ..before.ctn_mp.spec_index(c).view() })
            &&& after.ctn_mp.spec_index(c).view().children.view() == if c == parent { before.ctn_mp.spec_index(c).view().children.view().push(child) } else { before.ctn_mp.spec_index(c).view().children.view() }
            &&& c != parent ==> after.ctn_mp.spec_index(c).view().owned_pages == before.ctn_mp.spec_index(c).view().owned_pages
            &&& after.ctn_mp.spec_index(c).locking_thread() == before.ctn_mp.spec_index(c).locking_thread()
            &&& after.ctn_mp.spec_index(c).write_owner_u() == before.ctn_mp.spec_index(c).write_owner_u()
            &&& after.ctn_mp.spec_index(c).being_killed() == before.ctn_mp.spec_index(c).being_killed()
        },
        after.ctn_mp.spec_index(parent).view().owned_pages.view().subset_of(before.ctn_mp.spec_index(parent).view().owned_pages.view()),
        moved.subset_of(before.ctn_mp.spec_index(parent).view().owned_pages.view()),
        after.ctn_mp.spec_index(parent).view().owned_pages.view() == before.ctn_mp.spec_index(parent).view().owned_pages.view().difference(moved),
        after.ctn_mp.spec_index(parent).view().owned_pages.view().contains(thread_page),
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
        after.ctn_mp.spec_index(child).view().root_process == process,
        after.ctn_mp.spec_index(child).view_ghost().owned_processes.view() == set![process],
        after.ctn_mp.spec_index(child).view_ghost().owned_threads.view().is_empty(),
        after.ctn_mp.spec_index(child).view_ghost().owned_endpoints.view().is_empty(),
        after.ctn_mp.spec_index(child).view().owned_pages.view() == moved,
        after.ctn_mp.spec_index(child).view_rodata().view().parent == Some(parent),
        after.ctn_mp.spec_index(child).view_rodata().view().depth == before.ctn_mp.spec_index(parent).view_rodata().view().depth + 1,
        scheduler_shards_of(after.sched_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().scheduler)) == Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
        after.ctn_mp.spec_index(child).view_rodata().view().pcid_allocator == pcid_allocator,
        after.pcid_allc_mp.spec_index(pcid_allocator).locking_thread() is None,
        after.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.spec_index(1usize) == 1,
        forall|pcid: Pcid| #![trigger after.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.spec_index(pcid)]
            pcid_valid(pcid) && pcid != 1usize ==> after.pcid_allc_mp.spec_index(pcid_allocator).view().ref_counters.spec_index(pcid) == 0,
        after.allc_4k_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allocator_ptr_4k).quota.view().view() == funding - process_quota,
        after.allc_2m_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allocator_ptr_2m).quota.view().view() == 0,
        after.allc_1g_mp.spec_index(after.ctn_mp.spec_index(child).view_rodata().view().allocator_ptr_1g).quota.view().view() == 0,
        forall|p: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(p)] before.sched_mp.dom().contains(p) ==>
            scheduler_shards_of(after.sched_mp.spec_index(p)) == scheduler_shards_of(before.sched_mp.spec_index(p)),
        forall|p: RwLockPcidAllocatorPtr| #![trigger after.pcid_allc_mp.spec_index(p)] before.pcid_allc_mp.dom().contains(p) ==>
            after.pcid_allc_mp.spec_index(p).view().ref_counters.view() == before.pcid_allc_mp.spec_index(p).view().ref_counters.view()
            && after.pcid_allc_mp.spec_index(p).locking_thread() == before.pcid_allc_mp.spec_index(p).locking_thread(),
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
            let ancestors = pre.container_map[parent].uppertree_seq.push(parent);
            &&& post.container_map.dom() == pre.container_map.dom().insert(child)
            &&& forall|c: RwLockContainerPtr| #![trigger post.container_map[c]] pre.container_map.dom().contains(c) ==> post.container_map[c] == (ContainerU {
                    children: if c == parent { pre.container_map[c].children.push(child) } else { pre.container_map[c].children },
                    subtree_set: if ancestors.contains(c) { pre.container_map[c].subtree_set.insert(child) } else { pre.container_map[c].subtree_set },
                    owned_pages: if c == parent { post.container_map[parent].owned_pages } else { pre.container_map[c].owned_pages },
                    ..pre.container_map[c]
                })
            &&& post.container_map[parent].owned_pages.subset_of(pre.container_map[parent].owned_pages)
            &&& pre.container_map[parent].owned_pages.difference(post.container_map[parent].owned_pages) == moved
            &&& !moved.contains(thread_page)
            &&& post.container_map[parent].owned_pages.contains(thread_page)
            &&& moved.contains(post.container_map[child].cpu_set)
            &&& post.container_map[child] == (ContainerU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, lock_process_owner: Some(LockOwnerId::Some(0)), zombie: false, children: Seq::empty(), uppertree_seq: ancestors, subtree_set: Set::empty(),
                root_process: process, owned_processes: set![process], owned_threads: Set::empty(), owned_endpoints: Set::empty(), owned_pages: moved,
                parent: Some(parent), depth: (pre.container_map[parent].depth + 1) as usize, scheduler: Seq::new(NUM_CPUS as nat, |i: int| Seq::<RwLockThreadPtr>::empty()),
                cpu_set: post.container_map[child].cpu_set, cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id },
                cpu_offline_requests: Seq::new(NUM_CPUS as nat, |i: int| false), free_pcids: Set::range(1usize, PCID_MAX).remove(1usize),
                pcid_allocator_lock: LockStateU::Unlocked,
                quota_4k: (funding - process_quota) as usize, quota_2m: 0, quota_1g: 0, killed: false, cpu_set_killed: false,
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_container_projection_at(before, parent); kernel_container_projection_at(after, parent); kernel_container_projection_at(after, child);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let ancestors = pre.container_map[parent].uppertree_seq.push(parent);
    assert_maps_equal!(post.container_map, Map::new(pre.container_map.dom(), |c: RwLockContainerPtr| ContainerU {
        children: if c == parent { pre.container_map[c].children.push(child) } else { pre.container_map[c].children },
        subtree_set: if ancestors.contains(c) { pre.container_map[c].subtree_set.insert(child) } else { pre.container_map[c].subtree_set },
        owned_pages: if c == parent { post.container_map[parent].owned_pages } else { pre.container_map[c].owned_pages }, ..pre.container_map[c]
    }).insert(child, post.container_map[child]), c => {
        if before.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(before, c); kernel_container_projection_at(after, c);
            container_scheduler_wf_container_at(before.ctn_mp, before.sched_mp, c); container_allocator_wf_at(before.ctn_mp, before.allc_4k_mp, before.allc_2m_mp, before.allc_1g_mp, c);
            reveal(container_pcid_allocator_wf); reveal(container_cpu_set_wf);
        }
    });
    assert_seqs_equal!(post.container_map[child].children == Seq::empty());
    assert_sets_equal!(post.container_map[child].owned_pages, moved);
    assert_sets_equal!(pre.container_map[parent].owned_pages.difference(post.container_map[parent].owned_pages), moved);
    assert_sets_equal!(post.container_map[child].free_pcids, Set::range(1usize, PCID_MAX).remove(1usize));
}

pub proof fn kernel_cpu_and_page_owner_changed_implies_u_step(before: &KernelK, after: &KernelK, cpu: CpuId, source: RwLockContainerPtr, target: RwLockContainerPtr, page: PagePtr)
    requires
        before.inv(),
        after.inv(),
        index_valid(NUM_CPUS, cpu),
        *after == (KernelK { pg_arr: after.pg_arr, ctn_mp: after.ctn_mp, cpu_arr: after.cpu_arr,
            cpu_set_mp: after.cpu_set_mp, sched_mp: after.sched_mp, ..*before }),
        after.cpu_arr.entries_unchanged_except(&before.cpu_arr, cpu),
        after.cpu_arr.spec_index(cpu).value.view().view().owning_container == target,
        after.cpu_arr.spec_index(cpu).value.view().view().state == before.cpu_arr.spec_index(cpu).value.view().view().state,
        after.cpu_arr.spec_index(cpu).value.view().view().current_process == before.cpu_arr.spec_index(cpu).value.view().view().current_process,
        after.cpu_arr.spec_index(cpu).value.view().view().current_thread == before.cpu_arr.spec_index(cpu).value.view().view().current_thread,
        after.cpu_arr.spec_index(cpu).value.locking_thread() is None,
        after.cpu_arr.spec_index(cpu).value.being_killed() == before.cpu_arr.spec_index(cpu).value.being_killed(),
        forall|s: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(s)] before.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(after.sched_mp.spec_index(s)) == scheduler_shards_of(before.sched_mp.spec_index(s)),
        source != target,
        before.ctn_mp.dom().contains(source),
        before.ctn_mp.dom().contains(target),
        before.ctn_mp.spec_index(source).view().owned_pages.view().contains(page),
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
            &&& after.ctn_mp.spec_index(c).view() == (Container { owned_pages: after.ctn_mp.spec_index(c).view().owned_pages, ..before.ctn_mp.spec_index(c).view() })
            &&& after.ctn_mp.spec_index(c).view().owned_pages.view() == if c == source { before.ctn_mp.spec_index(c).view().owned_pages.view().remove(page) }
                else if c == target { before.ctn_mp.spec_index(c).view().owned_pages.view().insert(page) } else { before.ctn_mp.spec_index(c).view().owned_pages.view() }
        },
    ensures
        kernel_u_cpu_and_page_owner_changed(kernel_k_to_kernel_u(*before), kernel_k_to_kernel_u(*after), cpu, source, target, page),
{
    reveal(kernel_u_cpu_and_page_owner_changed);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_owner_changed_implies_u_cpu_array(before, after, cpu, target);
    kernel_page_owner_changed_implies_u_container_map(before, after, source, target, page);
    kernel_process_maps_unchanged_implies_u_process_map(before, after); kernel_thread_map_unchanged_implies_u_thread_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

pub proof fn kernel_peer_scheduled_and_locks_released_implies_u_step(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
)
    requires
        (after.cpu_op.view().view()[cpu_id as int] is User) == (before.cpu_op.view().view()[cpu_id as int] is User),
        after.inv(),
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, wake_cpu),
        before.thrd_mp.dom().contains(caller),
        before.thrd_mp.dom().contains(peer),
        caller != peer,
        before.ep_mp.dom().contains(endpoint),
        !(before.thrd_mp.spec_index(peer).view().state is SCHEDULED),
        !(before.thrd_mp.spec_index(peer).view().state is RUNNING),
        descriptor matches Some((receiver, index)) ==> (receiver == caller || receiver == peer) && edp_idx_valid(index),
        *after == (KernelK { cpu_arr: after.cpu_arr, cpu_op: after.cpu_op, prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, ep_mp: after.ep_mp, sched_mp: after.sched_mp, ..*before }),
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
            &&& after.thrd_mp.spec_index(t).view().state == if t == peer { ThreadState::SCHEDULED { cpu_id: wake_cpu } } else { before.thrd_mp.spec_index(t).view().state }
            &&& after.thrd_mp.spec_index(t).view().caller == before.thrd_mp.spec_index(t).view().caller
            &&& after.thrd_mp.spec_index(t).view().callee == before.thrd_mp.spec_index(t).view().callee
            &&& after.thrd_mp.spec_index(t).view().owning_container == before.thrd_mp.spec_index(t).view().owning_container
            &&& after.thrd_mp.spec_index(t).view().owning_proc == before.thrd_mp.spec_index(t).view().owning_proc
            &&& after.thrd_mp.spec_index(t).view().last_cpu == before.thrd_mp.spec_index(t).view().last_cpu
            &&& after.thrd_mp.spec_index(t).view().quota_4k == before.thrd_mp.spec_index(t).view().quota_4k
            &&& after.thrd_mp.spec_index(t).view().quota_2m == before.thrd_mp.spec_index(t).view().quota_2m
            &&& after.thrd_mp.spec_index(t).view().quota_1g == before.thrd_mp.spec_index(t).view().quota_1g
            &&& after.thrd_mp.spec_index(t).view().endpoint_descriptors.view() == if descriptor is Some && t == descriptor->Some_0.0 {
                before.thrd_mp.spec_index(t).view().endpoint_descriptors.view().update(descriptor->Some_0.1 as int, Some(endpoint))
            } else { before.thrd_mp.spec_index(t).view().endpoint_descriptors.view() }
            &&& after.thrd_mp.spec_index(t).view().blocking_endpoint_ptr == if t == peer { None } else { before.thrd_mp.spec_index(t).view().blocking_endpoint_ptr }
            &&& after.thrd_mp.spec_index(t).view().ipc_payload == if t == peer { IpcPayload::Empty } else { before.thrd_mp.spec_index(t).view().ipc_payload }
            &&& after.thrd_mp.spec_index(t).view().pager_endpoint_index == before.thrd_mp.spec_index(t).view().pager_endpoint_index
            &&& after.thrd_mp.spec_index(t).view().error_code == if t == peer { Some(result) } else { before.thrd_mp.spec_index(t).view().error_code }
            &&& after.thrd_mp.spec_index(t).view().trap_frame == before.thrd_mp.spec_index(t).view().trap_frame
            &&& t != caller ==> after.thrd_mp.spec_index(t).view().syscall_progress == before.thrd_mp.spec_index(t).view().syscall_progress
            &&& after.thrd_mp.spec_index(t).being_killed() == before.thrd_mp.spec_index(t).being_killed()
            &&& if t == caller || t == peer { after.thrd_mp.spec_index(t).locking_thread() is None }
                else { after.thrd_mp.spec_index(t).locking_thread() == before.thrd_mp.spec_index(t).locking_thread() }
        },
        after.ep_mp.dom() == before.ep_mp.dom(),
        forall|e: RwLockEndpointPtr| #![trigger after.ep_mp.spec_index(e)] before.ep_mp.dom().contains(e) ==> {
            &&& after.ep_mp.spec_index(e).view().queue.view() == if e == endpoint && dequeue { before.ep_mp.spec_index(e).view().queue.view().skip(1) } else { before.ep_mp.spec_index(e).view().queue.view() }
            &&& after.ep_mp.spec_index(e).view().queue_state == before.ep_mp.spec_index(e).view().queue_state
            &&& after.ep_mp.spec_index(e).view().owning_container == before.ep_mp.spec_index(e).view().owning_container
            &&& after.ep_mp.spec_index(e).view().owning_threads.view()
                == if e == endpoint && descriptor is Some { before.ep_mp.spec_index(e).view().owning_threads.view().insert(descriptor->Some_0) } else { before.ep_mp.spec_index(e).view().owning_threads.view() }
            &&& after.ep_mp.spec_index(e).being_killed() == before.ep_mp.spec_index(e).being_killed()
            &&& if e == endpoint { after.ep_mp.spec_index(e).locking_thread() is None } else { after.ep_mp.spec_index(e).locking_thread() == before.ep_mp.spec_index(e).locking_thread() }
        },
        after.sched_mp.dom() == before.sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(s)] before.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(after.sched_mp.spec_index(s)) == if s == before.ctn_mp.spec_index(before.thrd_mp.spec_index(peer).view().owning_container).view_rodata().view().scheduler {
                scheduler_shards_of(before.sched_mp.spec_index(s)).update(wake_cpu as int, scheduler_shards_of(before.sched_mp.spec_index(s))[wake_cpu as int].push(peer))
            } else { scheduler_shards_of(before.sched_mp.spec_index(s)) },
    ensures
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
        kernel_k_to_kernel_u(*before).thread_map.dom().contains(caller),
        kernel_k_to_kernel_u(*before).thread_map[caller].syscall_progress == before.thrd_mp.spec_index(caller).view().syscall_progress.view(),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            let threads = match descriptor {
                Some((receiver, index)) => pre.thread_map.insert(receiver, ThreadU { endpoint_descriptors: pre.thread_map[receiver].endpoint_descriptors.update(index as int, Some(endpoint)), ..pre.thread_map[receiver] }),
                None => pre.thread_map,
            };
            let container = pre.thread_map[peer].owning_container;
            post == (KernelU {
                cpu_array: pre.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_array[cpu_id as int] }),
                container_map: pre.container_map.insert(container, ContainerU {
                    scheduler: pre.container_map[container].scheduler.update(wake_cpu as int, pre.container_map[container].scheduler[wake_cpu as int].push(peer)),
                    ..pre.container_map[container]
                }),
                thread_map: threads.insert(caller, ThreadU {
                    lock_state: LockStateU::Unlocked, syscall_progress: after.thrd_mp.spec_index(caller).view().syscall_progress.view(), ..threads[caller]
                }).insert(peer, ThreadU {
                    lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu }, blocking_endpoint_ptr: None, ipc_payload: IpcPayload::Empty, error_code: Some(result), ..threads[peer]
                }),
                endpoint_map: pre.endpoint_map.insert(endpoint, EndpointU { lock_state: LockStateU::Unlocked,
                    queue: if dequeue { pre.endpoint_map[endpoint].queue.skip(1) } else { pre.endpoint_map[endpoint].queue },
                    owning_threads: if descriptor is Some { pre.endpoint_map[endpoint].owning_threads.insert(descriptor->Some_0) } else { pre.endpoint_map[endpoint].owning_threads }, ..pre.endpoint_map[endpoint]
                }),
                ..pre
            })
        }),
{
    kernel_peer_scheduled_and_locks_released_implies_u_cpu_array(before, after, cpu_id, caller, peer, wake_cpu, endpoint, result, dequeue, descriptor);
    kernel_peer_scheduled_and_locks_released_implies_u_process_map(before, after, cpu_id, caller, peer, wake_cpu, endpoint, result, dequeue, descriptor);
    kernel_peer_scheduled_and_locks_released_implies_u_container_map(before, after, cpu_id, caller, peer, wake_cpu, endpoint, result, dequeue, descriptor);
    kernel_peer_scheduled_and_locks_released_implies_u_thread_map(before, after, cpu_id, caller, peer, wake_cpu, endpoint, result, dequeue, descriptor);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_thread_projection_at(before, caller); kernel_thread_projection_at(before, peer);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.endpoint_map, pre.endpoint_map.insert(endpoint, EndpointU { lock_state: LockStateU::Unlocked,
        queue: if dequeue { pre.endpoint_map[endpoint].queue.skip(1) } else { pre.endpoint_map[endpoint].queue },
        owning_threads: if descriptor is Some { pre.endpoint_map[endpoint].owning_threads.insert(descriptor->Some_0) } else { pre.endpoint_map[endpoint].owning_threads }, ..pre.endpoint_map[endpoint]
    }), e => { if before.ep_mp.dom().contains(e) { kernel_endpoint_projection_at(before, e); kernel_endpoint_projection_at(after, e); } });
}

/// The peer-scheduled transition projects to the cpu array with only `cpu_id` unlocked.
proof fn kernel_peer_scheduled_and_locks_released_implies_u_cpu_array(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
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
            kernel_k_to_kernel_u(*after).cpu_array == pre.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_array[cpu_id as int] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); reveal(kernel_cpu_nonlock_fields_unchanged);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_seqs_equal!(post.cpu_array == pre.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_array[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
    });
}

/// The peer-scheduled transition leaves the process map projection unchanged.
proof fn kernel_peer_scheduled_and_locks_released_implies_u_process_map(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
)
    requires
        *after == (KernelK { cpu_arr: after.cpu_arr, cpu_op: after.cpu_op, prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, ep_mp: after.ep_mp, sched_mp: after.sched_mp, ..*before }),
        kernel_process_nonlock_fields_unchanged(before.prc_mp, after.prc_mp),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) ==>
            after.prc_mp.spec_index(p).locking_thread() == before.prc_mp.spec_index(p).locking_thread(),
    ensures kernel_k_to_kernel_u(*after).process_map == kernel_k_to_kernel_u(*before).process_map,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); reveal(kernel_process_nonlock_fields_unchanged);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.process_map, pre.process_map, p => { if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); kernel_process_projection_at(after, p); } });
}

/// The peer-scheduled transition projects to the container map with `peer` pushed on shard `wake_cpu` of its container's scheduler.
proof fn kernel_peer_scheduled_and_locks_released_implies_u_container_map(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
)
    requires
        container_thread_wf(after.ctn_mp, after.thrd_mp),
        container_scheduler_wf(after.ctn_mp, after.sched_mp),
        index_valid(NUM_CPUS, wake_cpu),
        before.thrd_mp.dom().contains(peer),
        *after == (KernelK { cpu_arr: after.cpu_arr, cpu_op: after.cpu_op, prc_mp: after.prc_mp, thrd_mp: after.thrd_mp, ep_mp: after.ep_mp, sched_mp: after.sched_mp, ..*before }),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        after.thrd_mp.spec_index(peer).view().owning_container == before.thrd_mp.spec_index(peer).view().owning_container,
        after.sched_mp.dom() == before.sched_mp.dom(),
        forall|s: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(s)] before.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(after.sched_mp.spec_index(s)) == if s == before.ctn_mp.spec_index(before.thrd_mp.spec_index(peer).view().owning_container).view_rodata().view().scheduler {
                scheduler_shards_of(before.sched_mp.spec_index(s)).update(wake_cpu as int, scheduler_shards_of(before.sched_mp.spec_index(s))[wake_cpu as int].push(peer))
            } else { scheduler_shards_of(before.sched_mp.spec_index(s)) },
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let container = pre.thread_map[peer].owning_container;
            kernel_k_to_kernel_u(*after).container_map == pre.container_map.insert(container, ContainerU {
                scheduler: pre.container_map[container].scheduler.update(wake_cpu as int, pre.container_map[container].scheduler[wake_cpu as int].push(peer)), ..pre.container_map[container]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_thread_projection_at(before, peer);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let container = pre.thread_map[peer].owning_container;
    assert_maps_equal!(post.container_map, pre.container_map.insert(container, ContainerU {
        scheduler: pre.container_map[container].scheduler.update(wake_cpu as int, pre.container_map[container].scheduler[wake_cpu as int].push(peer)), ..pre.container_map[container]
    }), p => {
        if before.ctn_mp.dom().contains(p) { kernel_container_projection_at(before, p); kernel_container_projection_at(after, p); }
        if before.ctn_mp.dom().contains(container) { kernel_container_projection_at(before, container); }
        reveal(container_thread_wf); reveal(container_scheduler_wf);
    });
}

/// The peer-scheduled transition projects to the thread map with the descriptor installed, `caller` unlocked, and `peer` scheduled on `wake_cpu`.
proof fn kernel_peer_scheduled_and_locks_released_implies_u_thread_map(
    before: &KernelK, after: &KernelK, cpu_id: CpuId, caller: RwLockThreadPtr, peer: RwLockThreadPtr,
    wake_cpu: CpuId, endpoint: RwLockEndpointPtr, result: RetValueType, dequeue: bool, descriptor: Option<(RwLockThreadPtr, EndpointIdx)>,
)
    requires
        after.cpu_regs.view().view() == before.cpu_regs.view().view(),
        after.cpu_trap_frame.view().view() == before.cpu_trap_frame.view().view(),
        forall|i: CpuId| #![trigger after.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) ==> (after.cpu_op.view().view()[i as int] is User) == (before.cpu_op.view().view()[i as int] is User),
        thread_cpu_wf(after.thrd_mp, after.cpu_arr),
        !(before.thrd_mp.spec_index(peer).view().state is RUNNING),
        before.thrd_mp.dom().contains(caller),
        before.thrd_mp.dom().contains(peer),
        caller != peer,
        descriptor matches Some((receiver, index)) ==> (receiver == caller || receiver == peer) && edp_idx_valid(index),
        after.thrd_mp.dom() == before.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] before.thrd_mp.dom().contains(t) ==> {
            &&& after.thrd_mp.spec_index(t).view().state == if t == peer { ThreadState::SCHEDULED { cpu_id: wake_cpu } } else { before.thrd_mp.spec_index(t).view().state }
            &&& after.thrd_mp.spec_index(t).view().caller == before.thrd_mp.spec_index(t).view().caller
            &&& after.thrd_mp.spec_index(t).view().callee == before.thrd_mp.spec_index(t).view().callee
            &&& after.thrd_mp.spec_index(t).view().owning_container == before.thrd_mp.spec_index(t).view().owning_container
            &&& after.thrd_mp.spec_index(t).view().owning_proc == before.thrd_mp.spec_index(t).view().owning_proc
            &&& after.thrd_mp.spec_index(t).view().last_cpu == before.thrd_mp.spec_index(t).view().last_cpu
            &&& after.thrd_mp.spec_index(t).view().quota_4k == before.thrd_mp.spec_index(t).view().quota_4k
            &&& after.thrd_mp.spec_index(t).view().quota_2m == before.thrd_mp.spec_index(t).view().quota_2m
            &&& after.thrd_mp.spec_index(t).view().quota_1g == before.thrd_mp.spec_index(t).view().quota_1g
            &&& after.thrd_mp.spec_index(t).view().endpoint_descriptors.view() == if descriptor is Some && t == descriptor->Some_0.0 {
                before.thrd_mp.spec_index(t).view().endpoint_descriptors.view().update(descriptor->Some_0.1 as int, Some(endpoint))
            } else { before.thrd_mp.spec_index(t).view().endpoint_descriptors.view() }
            &&& after.thrd_mp.spec_index(t).view().blocking_endpoint_ptr == if t == peer { None } else { before.thrd_mp.spec_index(t).view().blocking_endpoint_ptr }
            &&& after.thrd_mp.spec_index(t).view().ipc_payload == if t == peer { IpcPayload::Empty } else { before.thrd_mp.spec_index(t).view().ipc_payload }
            &&& after.thrd_mp.spec_index(t).view().pager_endpoint_index == before.thrd_mp.spec_index(t).view().pager_endpoint_index
            &&& after.thrd_mp.spec_index(t).view().error_code == if t == peer { Some(result) } else { before.thrd_mp.spec_index(t).view().error_code }
            &&& after.thrd_mp.spec_index(t).view().trap_frame == before.thrd_mp.spec_index(t).view().trap_frame
            &&& t != caller ==> after.thrd_mp.spec_index(t).view().syscall_progress == before.thrd_mp.spec_index(t).view().syscall_progress
            &&& after.thrd_mp.spec_index(t).being_killed() == before.thrd_mp.spec_index(t).being_killed()
            &&& if t == caller || t == peer { after.thrd_mp.spec_index(t).locking_thread() is None }
                else { after.thrd_mp.spec_index(t).locking_thread() == before.thrd_mp.spec_index(t).locking_thread() }
        },
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let threads = match descriptor {
                Some((receiver, index)) => pre.thread_map.insert(receiver, ThreadU { endpoint_descriptors: pre.thread_map[receiver].endpoint_descriptors.update(index as int, Some(endpoint)), ..pre.thread_map[receiver] }),
                None => pre.thread_map,
            };
            kernel_k_to_kernel_u(*after).thread_map == threads.insert(caller, ThreadU {
                lock_state: LockStateU::Unlocked, syscall_progress: after.thrd_mp.spec_index(caller).view().syscall_progress.view(), ..threads[caller]
            }).insert(peer, ThreadU {
                lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu }, blocking_endpoint_ptr: None, ipc_payload: IpcPayload::Empty, error_code: Some(result), ..threads[peer]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    let threads = match descriptor {
        Some((receiver, index)) => pre.thread_map.insert(receiver, ThreadU { endpoint_descriptors: pre.thread_map[receiver].endpoint_descriptors.update(index as int, Some(endpoint)), ..pre.thread_map[receiver] }),
        None => pre.thread_map,
    };
    assert_maps_equal!(post.thread_map, threads.insert(caller, ThreadU {
        lock_state: LockStateU::Unlocked, syscall_progress: after.thrd_mp.spec_index(caller).view().syscall_progress.view(), ..threads[caller]
    }).insert(peer, ThreadU {
        lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id: wake_cpu }, blocking_endpoint_ptr: None, ipc_payload: IpcPayload::Empty, error_code: Some(result), ..threads[peer]
    }), t => {
        if before.thrd_mp.dom().contains(t) { kernel_thread_projection_at(before, t); kernel_thread_projection_at(after, t); } thread_cpu_wf_thread_at(after.thrd_mp, after.cpu_arr, t);
    });
}

} // verus!
