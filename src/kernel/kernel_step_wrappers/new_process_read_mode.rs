//! K->U lemmas of the new-process and new-container steps that hold the parent page table in read mode.
use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;

verus! {
/// Read-mode creation entry: the cpu, the process, the thread, the optional endpoint, and the optional container with its
/// optional cpu set become write-held while the process pagetable becomes read-held; window locks may rewrite the table's
/// lower half and its window lock states without changing its present mappings. `lctx` is aligned with `post`.
pub proof fn kernel_cpu_process_thread_endpoint_wlocked_pagetable_rlocked_implies_u_step(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    edp_ptr: Option<RwLockEndpointPtr>, container: Option<RwLockContainerPtr>, cpu_set_unlocked: Option<KernelK>, pcid_claimed: Option<RwLockContainerPtr>,
)
    requires
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        typed_lock_maps_aligned(post, lctx),
        lctx.cpu_id() == cpu_id,
        index_valid(NUM_CPUS, cpu_id),
        *post == (KernelK {
            cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, sched_mp: post.sched_mp, ctn_mp: post.ctn_mp, pt_mp: post.pt_mp,
            pt_lower: post.pt_lower, pcid_allc_mp: post.pcid_allc_mp, cpu_set_mp: post.cpu_set_mp, ..*pre
        }),
        match container {
            Some(c) => pre.ctn_mp.dom().contains(c) && post.ctn_mp.unchanged_except(&pre.ctn_mp, c) && typed_lock_map_contains_mode(lctx.container_lock_map(), c, TypedLockMode::Write),
            None => post.ctn_mp == pre.ctn_mp,
        },
        ({
            let table = post.prc_mp.spec_index(prc_ptr).view().pt_ptr;
            &&& !post.prc_mp.spec_index(prc_ptr).view().zombie
            &&& post.pt_mp.unchanged_except(&pre.pt_mp, table)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), table, TypedLockMode::Read)
            &&& post.pt_mp.spec_index(table).lock_state_u() == pre.pt_mp.spec_index(table).lock_state_u().with_reader(cpu_id)
        }),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        match edp_ptr { Some(e) => post.edp_mp.unchanged_except(&pre.edp_mp, e), None => post.edp_mp == pre.edp_mp },
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        edp_ptr is Some ==> typed_lock_map_contains_mode(lctx.endpoint_lock_map(), edp_ptr->Some_0, TypedLockMode::Write),
        match cpu_set_unlocked {
            Some(mid) => {
                let s = post.ctn_mp.spec_index(container->Some_0).view_rodata().view().cpu_set;
                &&& container is Some
                &&& container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)
                &&& *post == (KernelK { cpu_set_mp: post.cpu_set_mp, ..mid })
                &&& post.cpu_set_mp.unchanged_except(&mid.cpu_set_mp, s)
                &&& post.cpu_set_mp.spec_index(s).being_killed() == mid.cpu_set_mp.spec_index(s).being_killed()
                &&& typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), s, TypedLockMode::Write)
                &&& kernel_container_nonlock_fields_and_quotas_unchanged(pre, &mid)
            },
            None => match pcid_claimed {
                Some(_) => kernel_container_nonlock_fields_and_quotas_unchanged(pre, &KernelK { pcid_allc_mp: pre.pcid_allc_mp, ..*post }),
                None => kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
            },
        },
        pcid_claimed matches Some(c) ==> {
            &&& container is None && cpu_set_unlocked is None
            &&& pre.ctn_mp.dom().contains(c)
            &&& container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)
            &&& post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)
        },
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
            pre.pt_mp.dom().contains(p) && p != post.prc_mp.spec_index(prc_ptr).view().pt_ptr
            ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks,
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
    ensures
        forall|c: CpuId| #![trigger kernel_k_to_kernel_u(*pre).cpu_arr[c as int]] index_valid(NUM_CPUS, c) ==> kernel_k_to_kernel_u(*pre).cpu_arr[c as int] == (CpuU {
            lock_state: pre.cpu_arr.spec_index(c).value.lock_state_u(), owning_ctn: pre.cpu_arr.spec_index(c).value.view().view().owning_ctn,
            state: pre.cpu_arr.spec_index(c).value.view().view().state, current_prc: pre.cpu_arr.spec_index(c).value.view().view().current_prc,
            current_thrd: pre.cpu_arr.spec_index(c).value.view().view().current_thrd, being_killed: pre.cpu_arr.spec_index(c).value.being_killed(),
            op: pre.cpu_op.view().view()[c as int],
        }),
        post.inv() ==> kernel_k_to_kernel_u(*pre).kernel_l4_end == post.pt_mp.spec_index(post.prc_mp.spec_index(prc_ptr).view().pt_ptr).view().higher.kernel_l4_end,
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::WriteLocked { writer: cpu_id };
            let table = post.prc_mp.spec_index(prc_ptr).view().pt_ptr;
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_arr[cpu_id as int] }),
                ctn_mp: match container {
                    Some(c) => old_u.ctn_mp.insert(c, ContainerU {
                        lock_state: mode, write_owner: post.ctn_mp.spec_index(c).write_owner_u(),
                        cpu_set_lock: if cpu_set_unlocked is Some { mode } else { old_u.ctn_mp[c].cpu_set_lock }, ..old_u.ctn_mp[c]
                    }),
                    None => match pcid_claimed {
                        Some(c) => old_u.ctn_mp.insert(c, ContainerU {
                            free_pcids: post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view(), ..old_u.ctn_mp[c]
                        }),
                        None => old_u.ctn_mp,
                    },
                },
                prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU {
                    lock_state: mode, pt: Some(PageTableU {
                        lock_state: old_u.prc_mp[prc_ptr].pt->Some_0.lock_state.with_reader(cpu_id), pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pt_window_locks,
                        ..old_u.prc_mp[prc_ptr].pt->Some_0
                    }), ..old_u.prc_mp[prc_ptr]
                }),
                thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
                edp_mp: match edp_ptr {
                    Some(e) => old_u.edp_mp.insert(e, EndpointU { lock_state: mode, ..old_u.edp_mp.spec_index(e) }),
                    None => old_u.edp_mp,
                },
                ..old_u
            })
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let c = post.cpu_arr.spec_index(cpu_id).value.view().view();
            let thread = post.thrd_mp.spec_index(thrd_ptr);
            let t = thread.view();
            let table = post.prc_mp.spec_index(prc_ptr).view().pt_ptr;
            &&& old_u.cpu_arr[cpu_id as int] == (CpuU {
                lock_state: pre.cpu_arr.spec_index(cpu_id).value.lock_state_u(), owning_ctn: c.owning_ctn, state: c.state,
                current_prc: c.current_prc, current_thrd: c.current_thrd, being_killed: post.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: pre.cpu_op.view().view()[cpu_id as int],
            })
            &&& old_u.cpu_arr.len() == NUM_CPUS
            &&& old_u.ctn_mp.dom() == post.ctn_mp.dom()
            &&& old_u.prc_mp.dom() == post.prc_mp.dom()
            &&& old_u.thrd_mp.dom() == post.thrd_mp.dom()
            &&& old_u.edp_mp.dom() == post.edp_mp.dom()
            &&& old_u.prc_mp.spec_index(prc_ptr).lock_state == pre.prc_mp.spec_index(prc_ptr).lock_state_u()
            &&& old_u.prc_mp.spec_index(prc_ptr).being_killed == post.prc_mp.spec_index(prc_ptr).being_killed()
            &&& old_u.prc_mp.spec_index(prc_ptr).pcid == pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid
            &&& old_u.thrd_mp.spec_index(thrd_ptr) == (ThreadU {
                lock_state: pre.thrd_mp.spec_index(thrd_ptr).lock_state_u(), state: t.state, caller: t.caller, callee: t.callee,
                owning_ctn: t.owning_ctn, owning_prc: t.owning_prc, last_cpu: t.last_cpu, quota_4k: t.quota_4k, quota_2m: t.quota_2m, quota_1g: t.quota_1g,
                edp_descriptors: t.edp_descriptors.view(), blocking_edp_ptr: t.blocking_edp_ptr, ipc_payload: t.ipc_payload, pager_edp_idx: t.pager_edp_idx, pending_ret: t.pending_ret,
                regs: match t.state { ThreadState::RUNNING { cpu_id } => if pre.cpu_op.view().view()[cpu_id as int] is User { pre.cpu_regs.view().view()[cpu_id as int] } else { pre.cpu_trap_frame.view().view()[cpu_id].value() }, _ => t.trap_frame.view()->Some_0 },
                fp: if t.uses_fp && !(t.state is KILLED) && !(t.state is ZOMBIE) { Some(match t.state { ThreadState::RUNNING { cpu_id } => pre.cpu_fp.view().view().spec_index(cpu_id as int), _ => t.fp_area.view() }) } else { None },
                syscall_progress: t.syscall_progress.view(), being_killed: thread.being_killed(),
            })
            &&& edp_ptr is Some ==> old_u.edp_mp.spec_index(edp_ptr->Some_0).lock_state == pre.edp_mp.spec_index(edp_ptr->Some_0).lock_state_u()
            &&& container matches Some(c) ==> {
                &&& old_u.ctn_mp[c].lock_state == pre.ctn_mp.spec_index(c).lock_state_u()
                &&& cpu_set_unlocked is Some ==> old_u.ctn_mp[c].cpu_set_lock == pre.cpu_set_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().cpu_set).lock_state_u()
                &&& old_u.ctn_mp[c].being_killed == post.ctn_mp.spec_index(c).being_killed()
                &&& old_u.ctn_mp[c].zombie == post.ctn_mp.spec_index(c).view().zombie
                &&& old_u.ctn_mp[c].depth == post.ctn_mp.spec_index(c).view_rodata().view().depth
                &&& old_u.ctn_mp[c].free_pcids == post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
            }
            &&& pcid_claimed matches Some(c)
                ==> old_u.ctn_mp[c].free_pcids == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
            &&& old_u.prc_mp.spec_index(prc_ptr).pt is Some
            &&& old_u.prc_mp.spec_index(prc_ptr).pt->Some_0.lock_state == pre.pt_mp.spec_index(table).lock_state_u()
            &&& old_u.prc_mp.spec_index(prc_ptr).pt->Some_0.mapping_4k == whole_pagetable(post.pt_mp, post.pt_lower.view(), table).to_u(LockStateU::Unlocked).mapping_4k
            &&& old_u.prc_mp.spec_index(prc_ptr).pt->Some_0.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).lower.pt_window_locks
        }),
{
    kernel_k_to_kernel_u_implies_cpu_array_from_cpu_arr(pre);
    let table = post.prc_mp.spec_index(prc_ptr).view().pt_ptr;
    if post.inv() { reveal(default_pagetable_wf); reveal(pagetable_objects_wf); }
    if let Some(c) = container { post.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), c); }
    if cpu_set_unlocked is Some {
        post.cpu_set_mp.typed_lock_map_aligned_write_at(lctx.cpu_set_lock_map(), lctx.thread_id(), post.ctn_mp.spec_index(container->Some_0).view_rodata().view().cpu_set);
    }
    post.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), table);
    post.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr);
    post.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    if edp_ptr is Some { post.edp_mp.typed_lock_map_aligned_write_at(lctx.endpoint_lock_map(), lctx.thread_id(), edp_ptr->Some_0); }
    assert(post.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
    reveal(kernel_process_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
    reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    let mode = LockStateU::WriteLocked { writer: cpu_id };
    kernel_cpu_lock_mode_changed_implies_u_cpu_array(pre, post, cpu_id, mode);
    kernel_cpu_tlbs_and_nonlock_fields_unchanged_implies_u_cpu_tlb_eq(pre, post);
    if let Some(c) = pcid_claimed {
        let mid = KernelK { pcid_allc_mp: pre.pcid_allc_mp, ..*post };
        kernel_container_lock_mode_changed_implies_u_container_map(pre, &mid, container, mode, cpu_set_unlocked);
        kernel_pcid_allocator_changed_implies_u_container_free_pcids(&mid, post, c);
    } else {
        kernel_container_lock_mode_changed_implies_u_container_map(pre, post, container, mode, cpu_set_unlocked);
    }
    kernel_thread_lock_mode_changed_implies_u_thread_map(pre, post, thrd_ptr, mode);
    kernel_endpoint_lock_mode_changed_implies_u_endpoint_map(pre, post, edp_ptr, mode);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(new_u.prc_mp, old_u.prc_mp.insert(prc_ptr, ProcessU {
        lock_state: mode, pt: Some(PageTableU {
            lock_state: old_u.prc_mp[prc_ptr].pt->Some_0.lock_state.with_reader(cpu_id), pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pt_window_locks,
            ..old_u.prc_mp[prc_ptr].pt->Some_0
        }), ..old_u.prc_mp[prc_ptr]
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(process_pagetable_wf);
    });
    kernel_cpu_projection_at(pre, cpu_id);
    if pre.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(pre, prc_ptr); } if post.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(post, prc_ptr); }
    if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    if let Some(c) = container { if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); } }
    if let Some(c) = pcid_claimed { kernel_container_projection_at(pre, c); }
    if pre.edp_mp.dom().contains(edp_ptr->Some_0) { kernel_endpoint_projection_at(pre, edp_ptr->Some_0); }
    assert(old_u.prc_mp.spec_index(prc_ptr).pt->Some_0.mapping_4k == whole_pagetable(post.pt_mp, post.pt_lower.view(), table).to_u(LockStateU::Unlocked).mapping_4k
        && old_u.prc_mp.spec_index(prc_ptr).pt->Some_0.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).lower.pt_window_locks) by { reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(process_pagetable_wf); };
}

/// Read-mode new-process finish: the child's first thread is published while the cpu, the thread, the child, its tables,
/// and the endpoint are released and cpu `cpu_id`'s read hold on the parent's page table is dropped (other readers stay);
/// the parent's and the child's page tables take their window lock states from `post`.
pub proof fn kernel_new_thread_fields_and_unlocks_source_runlocked_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, uses_fp: bool, edp_ptr: Option<RwLockEndpointPtr>, source: RwLockProcessPtr,
)
    requires
        process_objects_wf(post.prc_mp),
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        source != prc_ptr && pre.prc_mp.dom().contains(source) && !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        index_valid(NUM_CPUS, cpu_id),
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == source,
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> if p == prc_ptr { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) ==> if p == thrd_ptr { post.thrd_mp.spec_index(p).locking_thread() is None } else { post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
            pre.edp_mp.dom().contains(p) ==> if edp_ptr == Some(p) { post.edp_mp.spec_index(p).locking_thread() is None } else { post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> if p == pre.prc_mp.spec_index(prc_ptr).view().pt_ptr { post.pt_mp.spec_index(p).locking_thread() is None }
                else if p == pre.prc_mp.spec_index(source).view().pt_ptr {
                    &&& pre.pt_mp.spec_index(p).rlocked_by_thread(cpu_id)
                    &&& post.pt_mp.spec_index(p).locking_thread() == (if pre.pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id).dom().is_empty() { RwLockState::None } else {
                        RwLockState::Read { reader_mp: pre.pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id) }
                    })
                }
                else { post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> if pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(p) { post.it_mp.spec_index(p).locking_thread() is None }
                else { post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread() },
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> if i == cpu_id { post.cpu_arr.spec_index(i).value.locking_thread() is None } else { post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread() },
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        post.thrd_mp.spec_index(new_thrd_ptr).locking_thread() is None,
    ensures
        ({
            let c = pre.cpu_arr.spec_index(cpu_id).value.view().view();
            kernel_k_to_kernel_u(*pre).cpu_arr[cpu_id as int] == (CpuU {
                lock_state: pre.cpu_arr.spec_index(cpu_id).value.lock_state_u(), owning_ctn: c.owning_ctn, state: c.state,
                current_prc: c.current_prc, current_thrd: c.current_thrd, being_killed: pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: pre.cpu_op.view().view()[cpu_id as int],
            })
        }),
        pre.thrd_mp.dom().contains(thrd_ptr) ==> {
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].syscall_progress == pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].edp_descriptors == pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].owning_prc == pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].owning_ctn == pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn
        },
        kernel_k_to_kernel_u(*post).prc_mp.spec_index(prc_ptr).owned_thrds.last() == new_thrd_ptr,
        ({
            let lock = kernel_k_to_kernel_u(*post).prc_mp[source].pt->Some_0.lock_state;
            lock == kernel_k_to_kernel_u(*pre).prc_mp[source].pt->Some_0.lock_state.without_reader(cpu_id)
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            &&& old_u.prc_mp[source].pt->Some_0.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks
            &&& old_u.prc_mp[prc_ptr].pt->Some_0.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            let lock = kernel_k_to_kernel_u(*post).prc_mp[source].pt->Some_0.lock_state;
            let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks;
            let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks;
            kernel_u_new_thread_changed(KernelU {
                cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_arr[cpu_id as int] }),
                prc_mp: old_u.prc_mp.insert(source, ProcessU {
                    pt: Some(PageTableU { lock_state: lock, pt_window_locks: source_windows, ..old_u.prc_mp[source].pt->Some_0 }), ..old_u.prc_mp[source]
                }).insert(prc_ptr, ProcessU {
                    lock_state: mode, pt: Some(PageTableU { lock_state: mode, pt_window_locks: child_windows, ..old_u.prc_mp[prc_ptr].pt->Some_0 }),
                    it: match old_u.prc_mp[prc_ptr].it { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
                    ..old_u.prc_mp[prc_ptr]
                }),
                thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
                edp_mp: match edp_ptr {
                    Some(e) => old_u.edp_mp.insert(e, EndpointU { lock_state: mode, ..old_u.edp_mp.spec_index(e) }),
                    None => old_u.edp_mp,
                },
                ..old_u
            }, kernel_k_to_kernel_u(*post), prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None)
        }),
{
    hide(Set::is_empty);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let mode = LockStateU::Unlocked;
    let lock = post_u.prc_mp[source].pt->Some_0.lock_state;
    let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks;
    let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks;
    let unlocked = old_u.prc_mp.insert(source, ProcessU {
        pt: Some(PageTableU { lock_state: lock, pt_window_locks: source_windows, ..old_u.prc_mp[source].pt->Some_0 }), ..old_u.prc_mp[source]
    }).insert(prc_ptr, ProcessU {
        lock_state: mode, pt: Some(PageTableU { lock_state: mode, pt_window_locks: child_windows, ..old_u.prc_mp[prc_ptr].pt->Some_0 }),
        it: match old_u.prc_mp[prc_ptr].it { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
        ..old_u.prc_mp[prc_ptr]
    });
    let pre_u = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_arr[cpu_id as int] }),
        prc_mp: unlocked,
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        edp_mp: match edp_ptr {
            Some(e) => old_u.edp_mp.insert(e, EndpointU { lock_state: mode, ..old_u.edp_mp.spec_index(e) }),
            None => old_u.edp_mp,
        },
        ..old_u
    };
    kernel_cpu_projection_at(post, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    assert(pre.prc_mp.dom().contains(prc_ptr) && pre.pt_mp.dom().contains(pre.prc_mp.spec_index(prc_ptr).view().pt_ptr)
        && pre.pt_mp.dom().contains(pre.prc_mp.spec_index(source).view().pt_ptr)) by { reveal(kernel_new_thread_fields); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source); };
    kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(pre, source);
    if post.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(post, prc_ptr); }
    if post.prc_mp.dom().contains(source) { kernel_process_projection_at(post, source); }
    if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    if post.thrd_mp.dom().contains(new_thrd_ptr) { kernel_thread_projection_at(post, new_thrd_ptr); }
    if let Some(e) = edp_ptr { if post.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(post, e); } if pre.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(pre, e); } }
    assert(lock == kernel_k_to_kernel_u(*pre).prc_mp[source].pt->Some_0.lock_state.without_reader(cpu_id)) by {
        reveal(kernel_new_thread_fields); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
        let table = pre.prc_mp.spec_index(source).view().pt_ptr;
        assert(table != pre.prc_mp.spec_index(prc_ptr).view().pt_ptr) by { reveal(process_pagetable_wf); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); };
    };
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(kernel_new_thread_fields); pre.irt.view().to_u_eq_owners_and_attached(); post.irt.view().to_u_eq_owners_and_attached(); };
    kernel_new_thread_fields_and_unlocks_source_runlocked_implies_u_process_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, source);
    assert(post_u.prc_mp.spec_index(prc_ptr).owned_thrds.last() == new_thrd_ptr
        && kernel_u_new_thread_changed(pre_u, post_u, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None)) by {
        kernel_new_thread_fields_and_unlocks_implies_u_cpu_array(pre, post, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_thread_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_endpoint_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_container_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None, None);
        reveal(kernel_new_thread_fields); reveal(kernel_u_new_thread_changed); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
        assert_seqs_equal!(post_u.thrd_mp.spec_index(new_thrd_ptr).edp_descriptors == Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { edp_ptr } else { None }));
    };
}

/// Read-mode new-container finish: the child root's first thread is published while the cpu, both containers, the parent
/// and root processes, the root's page table, the thread, and the endpoint are released and the thread's read hold on the
/// parent's page table by cpu `cpu_id` is dropped (other readers stay); the parent's and the root's page tables take their window
/// lock states from `post`.
pub proof fn kernel_new_thread_fields_and_parent_unlocks_source_runlocked_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, uses_fp: bool, edp_ptr: Option<RwLockEndpointPtr>, source: RwLockProcessPtr, source_container: RwLockContainerPtr,
)
    requires
        process_objects_wf(post.prc_mp),
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr is None,
        source_container != ctn_ptr && pre.ctn_mp.dom().contains(source_container),
        source != prc_ptr && pre.prc_mp.dom().contains(source) && !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        index_valid(NUM_CPUS, cpu_id),
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == source,
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) ==> if p == ctn_ptr || source_container == p { post.ctn_mp.spec_index(p).locking_thread() is None } else {
                post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
            },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> if p == prc_ptr || source == p { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) ==> if p == thrd_ptr { post.thrd_mp.spec_index(p).locking_thread() is None } else { post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
            pre.edp_mp.dom().contains(p) ==> if edp_ptr == Some(p) { post.edp_mp.spec_index(p).locking_thread() is None } else { post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> if p == pre.prc_mp.spec_index(prc_ptr).view().pt_ptr { post.pt_mp.spec_index(p).locking_thread() is None }
                else if p == pre.prc_mp.spec_index(source).view().pt_ptr {
                    &&& pre.pt_mp.spec_index(p).rlocked_by_thread(cpu_id)
                    &&& post.pt_mp.spec_index(p).locking_thread() == (if pre.pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id).dom().is_empty() { RwLockState::None } else {
                        RwLockState::Read { reader_mp: pre.pt_mp.spec_index(p).locking_thread()->Read_reader_mp.remove(cpu_id) }
                    })
                }
                else { post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> if i == cpu_id { post.cpu_arr.spec_index(i).value.locking_thread() is None } else { post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread() },
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        post.thrd_mp.spec_index(new_thrd_ptr).locking_thread() is None,
    ensures
        ({
            let c = pre.cpu_arr.spec_index(cpu_id).value.view().view();
            kernel_k_to_kernel_u(*pre).cpu_arr[cpu_id as int] == (CpuU {
                lock_state: pre.cpu_arr.spec_index(cpu_id).value.lock_state_u(), owning_ctn: c.owning_ctn, state: c.state,
                current_prc: c.current_prc, current_thrd: c.current_thrd, being_killed: pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: pre.cpu_op.view().view()[cpu_id as int],
            })
        }),
        pre.thrd_mp.dom().contains(thrd_ptr) ==> {
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].syscall_progress == pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].edp_descriptors == pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].owning_prc == pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc
            &&& kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr].owning_ctn == pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn
        },
        kernel_k_to_kernel_u(*pre).prc_mp.spec_index(prc_ptr).it is None,
        kernel_k_to_kernel_u(*post).prc_mp.spec_index(prc_ptr).owned_thrds.last() == new_thrd_ptr,
        ({
            let lock = kernel_k_to_kernel_u(*post).prc_mp[source].pt->Some_0.lock_state;
            lock == kernel_k_to_kernel_u(*pre).prc_mp[source].pt->Some_0.lock_state.without_reader(cpu_id)
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            &&& old_u.prc_mp[source].pt->Some_0.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks
            &&& old_u.prc_mp[prc_ptr].pt->Some_0.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            let lock = kernel_k_to_kernel_u(*post).prc_mp[source].pt->Some_0.lock_state;
            let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks;
            let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks;
            kernel_u_new_thread_changed(KernelU {
                cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_arr[cpu_id as int] }),
                ctn_mp: old_u.ctn_mp.insert(source_container, ContainerU { lock_state: mode, write_owner: None, ..old_u.ctn_mp[source_container] })
                    .insert(ctn_ptr, ContainerU { lock_state: mode, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }),
                prc_mp: old_u.prc_mp.insert(source, ProcessU {
                    lock_state: mode, pt: Some(PageTableU { lock_state: lock, pt_window_locks: source_windows, ..old_u.prc_mp[source].pt->Some_0 }),
                    ..old_u.prc_mp[source]
                }).insert(prc_ptr, ProcessU {
                    lock_state: mode, pt: Some(PageTableU { lock_state: mode, pt_window_locks: child_windows, ..old_u.prc_mp[prc_ptr].pt->Some_0 }),
                    it: None, ..old_u.prc_mp[prc_ptr]
                }),
                thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
                edp_mp: match edp_ptr {
                    Some(e) => old_u.edp_mp.insert(e, EndpointU { lock_state: mode, ..old_u.edp_mp.spec_index(e) }),
                    None => old_u.edp_mp,
                },
                ..old_u
            }, kernel_k_to_kernel_u(*post), prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let mode = LockStateU::Unlocked;
    let lock = post_u.prc_mp[source].pt->Some_0.lock_state;
    let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks;
    let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks;
    let unlocked = old_u.prc_mp.insert(source, ProcessU {
        lock_state: mode, pt: Some(PageTableU { lock_state: lock, pt_window_locks: source_windows, ..old_u.prc_mp[source].pt->Some_0 }),
        ..old_u.prc_mp[source]
    }).insert(prc_ptr, ProcessU {
        lock_state: mode, pt: Some(PageTableU { lock_state: mode, pt_window_locks: child_windows, ..old_u.prc_mp[prc_ptr].pt->Some_0 }),
        it: None, ..old_u.prc_mp[prc_ptr]
    });
    let pre_u = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_arr[cpu_id as int] }),
        ctn_mp: old_u.ctn_mp.insert(source_container, ContainerU { lock_state: mode, write_owner: None, ..old_u.ctn_mp[source_container] })
            .insert(ctn_ptr, ContainerU { lock_state: mode, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }),
        prc_mp: unlocked,
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        edp_mp: match edp_ptr {
            Some(e) => old_u.edp_mp.insert(e, EndpointU { lock_state: mode, ..old_u.edp_mp.spec_index(e) }),
            None => old_u.edp_mp,
        },
        ..old_u
    };
    assert(pre.prc_mp.dom().contains(prc_ptr) && post.prc_mp.dom() == pre.prc_mp.dom() && pre.thrd_mp.dom().contains(thrd_ptr) && post.thrd_mp.dom().contains(new_thrd_ptr)
        && pre.pt_mp.dom().contains(pre.prc_mp.spec_index(prc_ptr).view().pt_ptr) && pre.pt_mp.dom().contains(pre.prc_mp.spec_index(source).view().pt_ptr)) by {
        reveal(kernel_new_thread_fields); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
    };
    kernel_cpu_projection_at(pre, cpu_id); kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(pre, source); kernel_process_projection_at(post, source); kernel_thread_projection_at(pre, thrd_ptr);
    assert(lock == kernel_k_to_kernel_u(*pre).prc_mp[source].pt->Some_0.lock_state.without_reader(cpu_id)) by {
        reveal(kernel_new_thread_fields); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
        let table = pre.prc_mp.spec_index(source).view().pt_ptr;
        assert(table != pre.prc_mp.spec_index(prc_ptr).view().pt_ptr) by { reveal(process_pagetable_wf); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); };
    };
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(kernel_new_thread_fields); pre.irt.view().to_u_eq_owners_and_attached(); post.irt.view().to_u_eq_owners_and_attached(); };
    assert(post_u.prc_mp.spec_index(prc_ptr).owned_thrds.last() == new_thrd_ptr && old_u.prc_mp[prc_ptr].it is None
        && kernel_u_new_thread_changed(pre_u, post_u, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None)) by {
        kernel_new_thread_fields_and_unlocks_implies_u_cpu_array(pre, post, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_thread_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_endpoint_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_container_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None, Some(source_container));
        kernel_new_thread_fields_and_parent_unlocks_source_runlocked_implies_u_process_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, source);
        reveal(kernel_new_thread_fields); reveal(kernel_u_new_thread_changed); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
        kernel_new_thread_fields_implies_u_new_thread_entry(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None);
    };
}

/// Read-mode new-process finish projects to the child process recording the new thread, with the child, its tables,
/// and the parent's page table released to `lock`, the parent page table's remaining hold; both page tables take their
/// window lock states from `post`.
proof fn kernel_new_thread_fields_and_unlocks_source_runlocked_implies_u_process_map(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId,
    new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, uses_fp: bool, edp_ptr: Option<RwLockEndpointPtr>, source: RwLockProcessPtr,
)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        source != prc_ptr && pre.prc_mp.dom().contains(source) && !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == source,
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> if p == prc_ptr { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> if p == pre.prc_mp.spec_index(prc_ptr).view().pt_ptr { post.pt_mp.spec_index(p).locking_thread() is None }
                else if p == pre.prc_mp.spec_index(source).view().pt_ptr { !(post.pt_mp.spec_index(p).locking_thread() is Write) }
                else { post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> if pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(p) { post.it_mp.spec_index(p).locking_thread() is None }
                else { post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread() },
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let post_u = kernel_k_to_kernel_u(*post);
            let mode = LockStateU::Unlocked;
            let lock = post_u.prc_mp[source].pt->Some_0.lock_state;
            let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks;
            let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks;
            let unlocked = old_u.prc_mp.insert(source, ProcessU {
                pt: Some(PageTableU { lock_state: lock, pt_window_locks: source_windows, ..old_u.prc_mp[source].pt->Some_0 }), ..old_u.prc_mp[source]
            }).insert(prc_ptr, ProcessU {
                lock_state: mode, pt: Some(PageTableU { lock_state: mode, pt_window_locks: child_windows, ..old_u.prc_mp[prc_ptr].pt->Some_0 }),
                it: match old_u.prc_mp[prc_ptr].it { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
                ..old_u.prc_mp[prc_ptr]
            });
            let process = unlocked.spec_index(prc_ptr);
            post_u.prc_mp == unlocked.insert(prc_ptr, ProcessU { owned_thrds: process.owned_thrds.push(new_thrd_ptr), ..process })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let mode = LockStateU::Unlocked;
    let lock = post_u.prc_mp[source].pt->Some_0.lock_state;
    let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks;
    let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks;
    let unlocked = old_u.prc_mp.insert(source, ProcessU {
        pt: Some(PageTableU { lock_state: lock, pt_window_locks: source_windows, ..old_u.prc_mp[source].pt->Some_0 }), ..old_u.prc_mp[source]
    }).insert(prc_ptr, ProcessU {
        lock_state: mode, pt: Some(PageTableU { lock_state: mode, pt_window_locks: child_windows, ..old_u.prc_mp[prc_ptr].pt->Some_0 }),
        it: match old_u.prc_mp[prc_ptr].it { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
        ..old_u.prc_mp[prc_ptr]
    });
    let process = unlocked.spec_index(prc_ptr);
    assert_maps_equal!(post_u.prc_mp, unlocked.insert(prc_ptr, ProcessU { owned_thrds: process.owned_thrds.push(new_thrd_ptr), ..process }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(kernel_new_thread_fields); reveal(kernel_pagetable_nonlock_fields_unchanged);
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, prc_ptr);
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
    });
}
} // verus!
