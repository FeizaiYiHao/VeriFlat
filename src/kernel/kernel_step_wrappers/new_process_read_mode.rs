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
    ep_ptr: Option<RwLockEndpointPtr>, container: Option<RwLockContainerPtr>, cpu_set_unlocked: Option<KernelK>, pcid_locked: Option<RwLockContainerPtr>,
)
    requires
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        typed_lock_maps_aligned(post, lctx),
        lctx.cpu_id() == cpu_id,
        index_valid(NUM_CPUS, cpu_id),
        *post == (KernelK {
            cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, sched_mp: post.sched_mp, ctn_mp: post.ctn_mp, pt_mp: post.pt_mp,
            pt_lower: post.pt_lower, pcid_allc_mp: post.pcid_allc_mp, cpu_set_mp: post.cpu_set_mp, ..*pre
        }),
        match container {
            Some(c) => pre.ctn_mp.dom().contains(c) && post.ctn_mp.unchanged_except(&pre.ctn_mp, c) && typed_lock_map_contains_mode(lctx.container_lock_map(), c, TypedLockMode::Write),
            None => post.ctn_mp == pre.ctn_mp,
        },
        ({
            let table = post.prc_mp.spec_index(prc_ptr).view().pagetable;
            &&& !post.prc_mp.spec_index(prc_ptr).view().zombie
            &&& post.pt_mp.unchanged_except(&pre.pt_mp, table)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), table, TypedLockMode::Read)
            &&& post.pt_mp.spec_index(table).lock_state_u() == pre.pt_mp.spec_index(table).lock_state_u().with_reader(cpu_id)
        }),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        match ep_ptr { Some(e) => post.ep_mp.unchanged_except(&pre.ep_mp, e), None => post.ep_mp == pre.ep_mp },
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        ep_ptr is Some ==> typed_lock_map_contains_mode(lctx.endpoint_lock_map(), ep_ptr->Some_0, TypedLockMode::Write),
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
            None => match pcid_locked {
                Some(_) => kernel_container_nonlock_fields_and_quotas_unchanged(pre, &KernelK { pcid_allc_mp: pre.pcid_allc_mp, ..*post }),
                None => kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
            },
        },
        pcid_locked matches Some(c) ==> {
            let a = pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allocator;
            &&& container is None && cpu_set_unlocked is None
            &&& pre.ctn_mp.dom().contains(c)
            &&& container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)
            &&& post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, a)
            &&& post.pcid_allc_mp.spec_index(a).view() == pre.pcid_allc_mp.spec_index(a).view()
            &&& typed_lock_map_contains_mode(lctx.pcid_allocator_lock_map(), a, TypedLockMode::Write)
        },
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
            pre.pt_mp.dom().contains(p) && p != post.prc_mp.spec_index(prc_ptr).view().pagetable
            ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
    ensures
        forall|c: CpuId| #![trigger kernel_k_to_kernel_u(*pre).cpu_array[c as int]] index_valid(NUM_CPUS, c) ==> kernel_k_to_kernel_u(*pre).cpu_array[c as int] == (CpuU {
            lock_state: pre.cpu_arr.spec_index(c).value.lock_state_u(), owning_container: pre.cpu_arr.spec_index(c).value.view().view().owning_container,
            state: pre.cpu_arr.spec_index(c).value.view().view().state, current_process: pre.cpu_arr.spec_index(c).value.view().view().current_process,
            current_thread: pre.cpu_arr.spec_index(c).value.view().view().current_thread, killed: pre.cpu_arr.spec_index(c).value.being_killed(),
            op: pre.cpu_op.view().view()[c as int],
        }),
        post.inv() ==> kernel_k_to_kernel_u(*pre).kernel_l4_end == post.pt_mp.spec_index(post.prc_mp.spec_index(prc_ptr).view().pagetable).view().higher.kernel_l4_end,
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::WriteLocked { writer: cpu_id };
            let table = post.prc_mp.spec_index(prc_ptr).view().pagetable;
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_array[cpu_id as int] }),
                container_map: match container {
                    Some(c) => old_u.container_map.insert(c, ContainerU {
                        lock_state: mode, lock_process_owner: post.ctn_mp.spec_index(c).lock_process_owner_u(),
                        cpu_set_lock: if cpu_set_unlocked is Some { mode } else { old_u.container_map[c].cpu_set_lock }, ..old_u.container_map[c]
                    }),
                    None => match pcid_locked {
                        Some(c) => old_u.container_map.insert(c, ContainerU { pcid_allocator_lock: mode, ..old_u.container_map[c] }),
                        None => old_u.container_map,
                    },
                },
                process_map: old_u.process_map.insert(prc_ptr, ProcessU {
                    lock_state: mode, pagetable: Some(PageTableU {
                        lock_state: old_u.process_map[prc_ptr].pagetable->Some_0.lock_state.with_reader(cpu_id), pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pagetable_window_locks,
                        ..old_u.process_map[prc_ptr].pagetable->Some_0
                    }), ..old_u.process_map[prc_ptr]
                }),
                thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thread_map.spec_index(thrd_ptr) }),
                endpoint_map: match ep_ptr {
                    Some(e) => old_u.endpoint_map.insert(e, EndpointU { lock_state: mode, ..old_u.endpoint_map.spec_index(e) }),
                    None => old_u.endpoint_map,
                },
                ..old_u
            })
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let c = post.cpu_arr.spec_index(cpu_id).value.view().view();
            let thread = post.thrd_mp.spec_index(thrd_ptr);
            let t = thread.view();
            let table = post.prc_mp.spec_index(prc_ptr).view().pagetable;
            &&& old_u.cpu_array[cpu_id as int] == (CpuU {
                lock_state: pre.cpu_arr.spec_index(cpu_id).value.lock_state_u(), owning_container: c.owning_container, state: c.state,
                current_process: c.current_process, current_thread: c.current_thread, killed: post.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: pre.cpu_op.view().view()[cpu_id as int],
            })
            &&& old_u.cpu_array.len() == NUM_CPUS
            &&& old_u.container_map.dom() == post.ctn_mp.dom()
            &&& old_u.process_map.dom() == post.prc_mp.dom()
            &&& old_u.thread_map.dom() == post.thrd_mp.dom()
            &&& old_u.endpoint_map.dom() == post.ep_mp.dom()
            &&& old_u.process_map.spec_index(prc_ptr).lock_state == pre.prc_mp.spec_index(prc_ptr).lock_state_u()
            &&& old_u.process_map.spec_index(prc_ptr).killed == post.prc_mp.spec_index(prc_ptr).being_killed()
            &&& old_u.thread_map.spec_index(thrd_ptr) == (ThreadU {
                lock_state: pre.thrd_mp.spec_index(thrd_ptr).lock_state_u(), state: t.state, caller: t.caller, callee: t.callee,
                owning_container: t.owning_container, owning_proc: t.owning_proc, last_cpu: t.last_cpu, quota_4k: t.quota_4k, quota_2m: t.quota_2m, quota_1g: t.quota_1g,
                endpoint_descriptors: t.endpoint_descriptors.view(), blocking_endpoint_ptr: t.blocking_endpoint_ptr, ipc_payload: t.ipc_payload, pager_endpoint_index: t.pager_endpoint_index,
                error_code: t.error_code, regs: match t.state { ThreadState::RUNNING { cpu_id } => if pre.cpu_op.view().view()[cpu_id as int] is User { pre.cpu_regs.view().view()[cpu_id as int] } else { pre.cpu_trap_frame.view().view()[cpu_id].value() }, _ => t.trap_frame.view()->Some_0 },
                syscall_progress: t.syscall_progress.view(), killed: thread.being_killed(),
            })
            &&& ep_ptr is Some ==> old_u.endpoint_map.spec_index(ep_ptr->Some_0).lock_state == pre.ep_mp.spec_index(ep_ptr->Some_0).lock_state_u()
            &&& container matches Some(c) ==> {
                &&& old_u.container_map[c].lock_state == pre.ctn_mp.spec_index(c).lock_state_u()
                &&& cpu_set_unlocked is Some ==> old_u.container_map[c].cpu_set_lock == pre.cpu_set_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().cpu_set).lock_state_u()
                &&& old_u.container_map[c].killed == post.ctn_mp.spec_index(c).being_killed()
                &&& old_u.container_map[c].zombie == post.ctn_mp.spec_index(c).view().zombie
                &&& old_u.container_map[c].depth == post.ctn_mp.spec_index(c).view_rodata().view().depth
                &&& old_u.container_map[c].free_pcids == PcidAllocator::free_pcids(post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allocator).view().ref_counters.view())
            }
            &&& old_u.process_map.spec_index(prc_ptr).pagetable is Some
            &&& old_u.process_map.spec_index(prc_ptr).pagetable->Some_0.lock_state == pre.pt_mp.spec_index(table).lock_state_u()
            &&& old_u.process_map.spec_index(prc_ptr).pagetable->Some_0.mapping_4k == whole_pagetable(post.pt_mp, post.pt_lower.view(), table).user_view(LockStateU::Unlocked).mapping_4k
            &&& old_u.process_map.spec_index(prc_ptr).pagetable->Some_0.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).lower.pagetable_window_locks
        }),
{
    kernel_k_to_kernel_u_implies_cpu_array_from_cpu_arr(pre);
    let table = post.prc_mp.spec_index(prc_ptr).view().pagetable;
    if post.inv() { reveal(KernelK::default_pagetable_wf); }
    if let Some(c) = container { post.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), c); }
    if cpu_set_unlocked is Some {
        post.cpu_set_mp.typed_lock_map_aligned_write_at(lctx.cpu_set_lock_map(), lctx.thread_id(), post.ctn_mp.spec_index(container->Some_0).view_rodata().view().cpu_set);
    }
    post.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), table);
    post.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr);
    post.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    if ep_ptr is Some { post.ep_mp.typed_lock_map_aligned_write_at(lctx.endpoint_lock_map(), lctx.thread_id(), ep_ptr->Some_0); }
    assert(post.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
    reveal(kernel_process_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
    reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    let mode = LockStateU::WriteLocked { writer: cpu_id };
    kernel_cpu_lock_mode_changed_implies_u_cpu_array(pre, post, cpu_id, mode);
    if let Some(c) = pcid_locked {
        let mid = KernelK { pcid_allc_mp: pre.pcid_allc_mp, ..*post };
        post.pcid_allc_mp.typed_lock_map_aligned_write_at(lctx.pcid_allocator_lock_map(), lctx.thread_id(), pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allocator);
        kernel_container_lock_mode_changed_implies_u_container_map(pre, &mid, container, mode, cpu_set_unlocked);
        kernel_pcid_allocator_lock_mode_changed_implies_u_step(&mid, post, c);
    } else {
        kernel_container_lock_mode_changed_implies_u_container_map(pre, post, container, mode, cpu_set_unlocked);
    }
    kernel_thread_lock_mode_changed_implies_u_thread_map(pre, post, thrd_ptr, mode);
    kernel_endpoint_lock_mode_changed_implies_u_endpoint_map(pre, post, ep_ptr, mode);
    let old_u = kernel_k_to_kernel_u(*pre);
    let new_u = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(new_u.process_map, old_u.process_map.insert(prc_ptr, ProcessU {
        lock_state: mode, pagetable: Some(PageTableU {
            lock_state: old_u.process_map[prc_ptr].pagetable->Some_0.lock_state.with_reader(cpu_id), pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pagetable_window_locks,
            ..old_u.process_map[prc_ptr].pagetable->Some_0
        }), ..old_u.process_map[prc_ptr]
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(process_pagetable_wf);
    });
    kernel_cpu_projection_at(pre, cpu_id);
    if pre.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(pre, prc_ptr); } if post.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(post, prc_ptr); }
    if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    if let Some(c) = container { if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); } }
    if pre.ep_mp.dom().contains(ep_ptr->Some_0) { kernel_endpoint_projection_at(pre, ep_ptr->Some_0); }
    assert(old_u.process_map.spec_index(prc_ptr).pagetable->Some_0.mapping_4k == whole_pagetable(post.pt_mp, post.pt_lower.view(), table).user_view(LockStateU::Unlocked).mapping_4k
        && old_u.process_map.spec_index(prc_ptr).pagetable->Some_0.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).lower.pagetable_window_locks) by { reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(process_pagetable_wf); };
}

/// Read-mode new-process finish: the child's first thread is published while the cpu, the thread, the child, its tables,
/// and the endpoint are released and cpu `cpu_id`'s read hold on the parent's page table is dropped (other readers stay);
/// the parent's and the child's page tables take their window lock states from `post`.
pub proof fn kernel_new_thread_fields_and_unlocks_source_runlocked_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, ep_ptr: Option<RwLockEndpointPtr>, source: RwLockProcessPtr,
)
    requires
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        source != prc_ptr && pre.prc_mp.dom().contains(source) && !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        index_valid(NUM_CPUS, cpu_id),
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source,
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).lock_process_owner_u() == pre.ctn_mp.spec_index(p).lock_process_owner_u(),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> if p == prc_ptr { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) ==> if p == thrd_ptr { post.thrd_mp.spec_index(p).locking_thread() is None } else { post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(p)]
            pre.ep_mp.dom().contains(p) ==> if ep_ptr == Some(p) { post.ep_mp.spec_index(p).locking_thread() is None } else { post.ep_mp.spec_index(p).locking_thread() == pre.ep_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> if p == pre.prc_mp.spec_index(prc_ptr).view().pagetable { post.pt_mp.spec_index(p).locking_thread() is None }
                else if p == pre.prc_mp.spec_index(source).view().pagetable {
                    &&& pre.pt_mp.spec_index(p).rlocked_by_thread(cpu_id)
                    &&& post.pt_mp.spec_index(p).locking_thread() == (if pre.pt_mp.spec_index(p).locking_thread()->Read_reader_map.remove(cpu_id).dom().is_empty() { RwLockState::None } else {
                        RwLockState::Read { reader_map: pre.pt_mp.spec_index(p).locking_thread()->Read_reader_map.remove(cpu_id) }
                    })
                }
                else { post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> if pre.prc_mp.spec_index(prc_ptr).view().iommu_table == Some(p) { post.it_mp.spec_index(p).locking_thread() is None }
                else { post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread() },
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> if i == cpu_id { post.cpu_arr.spec_index(i).value.locking_thread() is None } else { post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread() },
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        post.thrd_mp.spec_index(new_thrd_ptr).locking_thread() is None,
    ensures
        ({
            let c = pre.cpu_arr.spec_index(cpu_id).value.view().view();
            kernel_k_to_kernel_u(*pre).cpu_array[cpu_id as int] == (CpuU {
                lock_state: pre.cpu_arr.spec_index(cpu_id).value.lock_state_u(), owning_container: c.owning_container, state: c.state,
                current_process: c.current_process, current_thread: c.current_thread, killed: pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: pre.cpu_op.view().view()[cpu_id as int],
            })
        }),
        pre.thrd_mp.dom().contains(thrd_ptr) ==> {
            &&& kernel_k_to_kernel_u(*pre).thread_map[thrd_ptr].syscall_progress == pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*pre).thread_map[thrd_ptr].endpoint_descriptors == pre.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view()
            &&& kernel_k_to_kernel_u(*pre).thread_map[thrd_ptr].owning_proc == pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc
            &&& kernel_k_to_kernel_u(*pre).thread_map[thrd_ptr].owning_container == pre.thrd_mp.spec_index(thrd_ptr).view().owning_container
        },
        kernel_k_to_kernel_u(*post).process_map.spec_index(prc_ptr).owned_threads.last() == new_thrd_ptr,
        ({
            let lock = kernel_k_to_kernel_u(*post).process_map[source].pagetable->Some_0.lock_state;
            lock == kernel_k_to_kernel_u(*pre).process_map[source].pagetable->Some_0.lock_state.without_reader(cpu_id)
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            &&& old_u.process_map[source].pagetable->Some_0.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks
            &&& old_u.process_map[prc_ptr].pagetable->Some_0.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pagetable).lower.pagetable_window_locks
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            let lock = kernel_k_to_kernel_u(*post).process_map[source].pagetable->Some_0.lock_state;
            let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks;
            let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pagetable).lower.pagetable_window_locks;
            kernel_u_new_thread_changed(KernelU {
                cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_array[cpu_id as int] }),
                process_map: old_u.process_map.insert(source, ProcessU {
                    pagetable: Some(PageTableU { lock_state: lock, pagetable_window_locks: source_windows, ..old_u.process_map[source].pagetable->Some_0 }), ..old_u.process_map[source]
                }).insert(prc_ptr, ProcessU {
                    lock_state: mode, pagetable: Some(PageTableU { lock_state: mode, pagetable_window_locks: child_windows, ..old_u.process_map[prc_ptr].pagetable->Some_0 }),
                    iommu_table: match old_u.process_map[prc_ptr].iommu_table { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
                    ..old_u.process_map[prc_ptr]
                }),
                thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thread_map.spec_index(thrd_ptr) }),
                endpoint_map: match ep_ptr {
                    Some(e) => old_u.endpoint_map.insert(e, EndpointU { lock_state: mode, ..old_u.endpoint_map.spec_index(e) }),
                    None => old_u.endpoint_map,
                },
                ..old_u
            }, kernel_k_to_kernel_u(*post), prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let mode = LockStateU::Unlocked;
    let lock = post_u.process_map[source].pagetable->Some_0.lock_state;
    let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks;
    let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pagetable).lower.pagetable_window_locks;
    let unlocked = old_u.process_map.insert(source, ProcessU {
        pagetable: Some(PageTableU { lock_state: lock, pagetable_window_locks: source_windows, ..old_u.process_map[source].pagetable->Some_0 }), ..old_u.process_map[source]
    }).insert(prc_ptr, ProcessU {
        lock_state: mode, pagetable: Some(PageTableU { lock_state: mode, pagetable_window_locks: child_windows, ..old_u.process_map[prc_ptr].pagetable->Some_0 }),
        iommu_table: match old_u.process_map[prc_ptr].iommu_table { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
        ..old_u.process_map[prc_ptr]
    });
    let pre_u = KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_array[cpu_id as int] }),
        process_map: unlocked,
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thread_map.spec_index(thrd_ptr) }),
        endpoint_map: match ep_ptr {
            Some(e) => old_u.endpoint_map.insert(e, EndpointU { lock_state: mode, ..old_u.endpoint_map.spec_index(e) }),
            None => old_u.endpoint_map,
        },
        ..old_u
    };
    kernel_cpu_projection_at(post, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    assert(pre.prc_mp.dom().contains(prc_ptr) && pre.pt_mp.dom().contains(pre.prc_mp.spec_index(prc_ptr).view().pagetable)
        && pre.pt_mp.dom().contains(pre.prc_mp.spec_index(source).view().pagetable)) by { reveal(kernel_new_thread_fields); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source); };
    kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(pre, source);
    if post.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(post, prc_ptr); }
    if post.prc_mp.dom().contains(source) { kernel_process_projection_at(post, source); }
    if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    if post.thrd_mp.dom().contains(new_thrd_ptr) { kernel_thread_projection_at(post, new_thrd_ptr); }
    if let Some(e) = ep_ptr { if post.ep_mp.dom().contains(e) { kernel_endpoint_projection_at(post, e); } if pre.ep_mp.dom().contains(e) { kernel_endpoint_projection_at(pre, e); } }
    assert(lock == kernel_k_to_kernel_u(*pre).process_map[source].pagetable->Some_0.lock_state.without_reader(cpu_id)) by {
        reveal(kernel_new_thread_fields); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
        assert(post.prc_mp.spec_index(source).view().pagetable == pre.prc_mp.spec_index(source).view().pagetable);
        let table = pre.prc_mp.spec_index(source).view().pagetable;
        assert(table != pre.prc_mp.spec_index(prc_ptr).view().pagetable) by { reveal(process_pagetable_wf); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); };
        assert(pre.pt_mp.spec_index(table).locking_thread()->Read_reader_map.remove(cpu_id).dom() =~= pre.pt_mp.spec_index(table).lock_state_u().readers().remove(cpu_id));
    };
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(kernel_new_thread_fields); pre.irt.view().user_view_eq_owners_and_attached(); post.irt.view().user_view_eq_owners_and_attached(); };
    kernel_new_thread_fields_and_unlocks_source_runlocked_implies_u_process_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, source);
    assert(post_u.process_map.spec_index(prc_ptr).owned_threads.last() == new_thrd_ptr
        && kernel_u_new_thread_changed(pre_u, post_u, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None)) by {
        kernel_new_thread_fields_and_unlocks_implies_u_cpu_array(pre, post, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, new_thrd_ptr, initial_regs, ep_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_thread_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_endpoint_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_container_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None, None);
        reveal(kernel_new_thread_fields); reveal(kernel_u_new_thread_changed);
        assert_seqs_equal!(post_u.thread_map.spec_index(new_thrd_ptr).endpoint_descriptors == Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { ep_ptr } else { None }));
    };
}

/// Read-mode new-container finish: the child root's first thread is published while the cpu, both containers, the parent
/// and root processes, the root's page table, the thread, and the endpoint are released and the thread's read hold on the
/// parent's page table by cpu `cpu_id` is dropped (other readers stay); the parent's and the root's page tables take their window
/// lock states from `post`.
pub proof fn kernel_new_thread_fields_and_parent_unlocks_source_runlocked_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, ep_ptr: Option<RwLockEndpointPtr>, source: RwLockProcessPtr, source_container: RwLockContainerPtr,
)
    requires
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        container_scheduler_wf(post.ctn_mp, post.sched_mp),
        pre.prc_mp.spec_index(prc_ptr).view().iommu_table is None,
        source_container != ctn_ptr && pre.ctn_mp.dom().contains(source_container),
        source != prc_ptr && pre.prc_mp.dom().contains(source) && !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        index_valid(NUM_CPUS, cpu_id),
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source,
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) ==> if p == ctn_ptr || source_container == p { post.ctn_mp.spec_index(p).locking_thread() is None } else {
                post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).lock_process_owner_u() == pre.ctn_mp.spec_index(p).lock_process_owner_u()
            },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> if p == prc_ptr || source == p { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) ==> if p == thrd_ptr { post.thrd_mp.spec_index(p).locking_thread() is None } else { post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(p)]
            pre.ep_mp.dom().contains(p) ==> if ep_ptr == Some(p) { post.ep_mp.spec_index(p).locking_thread() is None } else { post.ep_mp.spec_index(p).locking_thread() == pre.ep_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> if p == pre.prc_mp.spec_index(prc_ptr).view().pagetable { post.pt_mp.spec_index(p).locking_thread() is None }
                else if p == pre.prc_mp.spec_index(source).view().pagetable {
                    &&& pre.pt_mp.spec_index(p).rlocked_by_thread(cpu_id)
                    &&& post.pt_mp.spec_index(p).locking_thread() == (if pre.pt_mp.spec_index(p).locking_thread()->Read_reader_map.remove(cpu_id).dom().is_empty() { RwLockState::None } else {
                        RwLockState::Read { reader_map: pre.pt_mp.spec_index(p).locking_thread()->Read_reader_map.remove(cpu_id) }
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
            kernel_k_to_kernel_u(*pre).cpu_array[cpu_id as int] == (CpuU {
                lock_state: pre.cpu_arr.spec_index(cpu_id).value.lock_state_u(), owning_container: c.owning_container, state: c.state,
                current_process: c.current_process, current_thread: c.current_thread, killed: pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: pre.cpu_op.view().view()[cpu_id as int],
            })
        }),
        pre.thrd_mp.dom().contains(thrd_ptr) ==> {
            &&& kernel_k_to_kernel_u(*pre).thread_map[thrd_ptr].syscall_progress == pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*pre).thread_map[thrd_ptr].endpoint_descriptors == pre.thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.view()
            &&& kernel_k_to_kernel_u(*pre).thread_map[thrd_ptr].owning_proc == pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc
            &&& kernel_k_to_kernel_u(*pre).thread_map[thrd_ptr].owning_container == pre.thrd_mp.spec_index(thrd_ptr).view().owning_container
        },
        kernel_k_to_kernel_u(*pre).process_map.spec_index(prc_ptr).iommu_table is None,
        kernel_k_to_kernel_u(*post).process_map.spec_index(prc_ptr).owned_threads.last() == new_thrd_ptr,
        ({
            let lock = kernel_k_to_kernel_u(*post).process_map[source].pagetable->Some_0.lock_state;
            lock == kernel_k_to_kernel_u(*pre).process_map[source].pagetable->Some_0.lock_state.without_reader(cpu_id)
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            &&& old_u.process_map[source].pagetable->Some_0.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks
            &&& old_u.process_map[prc_ptr].pagetable->Some_0.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pagetable).lower.pagetable_window_locks
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            let lock = kernel_k_to_kernel_u(*post).process_map[source].pagetable->Some_0.lock_state;
            let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks;
            let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pagetable).lower.pagetable_window_locks;
            kernel_u_new_thread_changed(KernelU {
                cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_array[cpu_id as int] }),
                container_map: old_u.container_map.insert(source_container, ContainerU { lock_state: mode, lock_process_owner: None, ..old_u.container_map[source_container] })
                    .insert(ctn_ptr, ContainerU { lock_state: mode, lock_process_owner: None, ..old_u.container_map[ctn_ptr] }),
                process_map: old_u.process_map.insert(source, ProcessU {
                    lock_state: mode, pagetable: Some(PageTableU { lock_state: lock, pagetable_window_locks: source_windows, ..old_u.process_map[source].pagetable->Some_0 }),
                    ..old_u.process_map[source]
                }).insert(prc_ptr, ProcessU {
                    lock_state: mode, pagetable: Some(PageTableU { lock_state: mode, pagetable_window_locks: child_windows, ..old_u.process_map[prc_ptr].pagetable->Some_0 }),
                    iommu_table: None, ..old_u.process_map[prc_ptr]
                }),
                thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thread_map.spec_index(thrd_ptr) }),
                endpoint_map: match ep_ptr {
                    Some(e) => old_u.endpoint_map.insert(e, EndpointU { lock_state: mode, ..old_u.endpoint_map.spec_index(e) }),
                    None => old_u.endpoint_map,
                },
                ..old_u
            }, kernel_k_to_kernel_u(*post), prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let mode = LockStateU::Unlocked;
    let lock = post_u.process_map[source].pagetable->Some_0.lock_state;
    let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks;
    let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pagetable).lower.pagetable_window_locks;
    let unlocked = old_u.process_map.insert(source, ProcessU {
        lock_state: mode, pagetable: Some(PageTableU { lock_state: lock, pagetable_window_locks: source_windows, ..old_u.process_map[source].pagetable->Some_0 }),
        ..old_u.process_map[source]
    }).insert(prc_ptr, ProcessU {
        lock_state: mode, pagetable: Some(PageTableU { lock_state: mode, pagetable_window_locks: child_windows, ..old_u.process_map[prc_ptr].pagetable->Some_0 }),
        iommu_table: None, ..old_u.process_map[prc_ptr]
    });
    let pre_u = KernelU {
        cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_array[cpu_id as int] }),
        container_map: old_u.container_map.insert(source_container, ContainerU { lock_state: mode, lock_process_owner: None, ..old_u.container_map[source_container] })
            .insert(ctn_ptr, ContainerU { lock_state: mode, lock_process_owner: None, ..old_u.container_map[ctn_ptr] }),
        process_map: unlocked,
        thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thread_map.spec_index(thrd_ptr) }),
        endpoint_map: match ep_ptr {
            Some(e) => old_u.endpoint_map.insert(e, EndpointU { lock_state: mode, ..old_u.endpoint_map.spec_index(e) }),
            None => old_u.endpoint_map,
        },
        ..old_u
    };
    assert(pre.prc_mp.dom().contains(prc_ptr) && post.prc_mp.dom() == pre.prc_mp.dom() && pre.thrd_mp.dom().contains(thrd_ptr) && post.thrd_mp.dom().contains(new_thrd_ptr)
        && pre.pt_mp.dom().contains(pre.prc_mp.spec_index(prc_ptr).view().pagetable) && pre.pt_mp.dom().contains(pre.prc_mp.spec_index(source).view().pagetable)) by {
        reveal(kernel_new_thread_fields); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
    };
    kernel_cpu_projection_at(pre, cpu_id); kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(pre, source); kernel_process_projection_at(post, source); kernel_thread_projection_at(pre, thrd_ptr);
    assert(lock == kernel_k_to_kernel_u(*pre).process_map[source].pagetable->Some_0.lock_state.without_reader(cpu_id)) by {
        reveal(kernel_new_thread_fields); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
        assert(post.prc_mp.spec_index(source).view().pagetable == pre.prc_mp.spec_index(source).view().pagetable);
        let table = pre.prc_mp.spec_index(source).view().pagetable;
        assert(table != pre.prc_mp.spec_index(prc_ptr).view().pagetable) by { reveal(process_pagetable_wf); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); };
        assert(pre.pt_mp.spec_index(table).locking_thread()->Read_reader_map.remove(cpu_id).dom() =~= pre.pt_mp.spec_index(table).lock_state_u().readers().remove(cpu_id));
    };
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(kernel_new_thread_fields); pre.irt.view().user_view_eq_owners_and_attached(); post.irt.view().user_view_eq_owners_and_attached(); };
    assert(post_u.process_map.spec_index(prc_ptr).owned_threads.last() == new_thrd_ptr && old_u.process_map[prc_ptr].iommu_table is None
        && kernel_u_new_thread_changed(pre_u, post_u, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None)) by {
        kernel_new_thread_fields_and_unlocks_implies_u_cpu_array(pre, post, cpu_id, prc_ptr, thrd_ptr, ctn_ptr, new_thrd_ptr, initial_regs, ep_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_thread_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_endpoint_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None);
        kernel_new_thread_fields_and_unlocks_implies_u_container_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None, Some(source_container));
        kernel_new_thread_fields_and_parent_unlocks_source_runlocked_implies_u_process_map(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, source);
        reveal(kernel_new_thread_fields); reveal(kernel_u_new_thread_changed);
        kernel_new_thread_fields_implies_u_new_thread_entry(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None);
    };
}

/// Read-mode new-process finish projects to the child process recording the new thread, with the child, its tables,
/// and the parent's page table released to `lock`, the parent page table's remaining hold; both page tables take their
/// window lock states from `post`.
proof fn kernel_new_thread_fields_and_unlocks_source_runlocked_implies_u_process_map(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId,
    new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, ep_ptr: Option<RwLockEndpointPtr>, source: RwLockProcessPtr,
)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        source != prc_ptr && pre.prc_mp.dom().contains(source) && !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, ep_ptr, None),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source,
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> if p == prc_ptr { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> if p == pre.prc_mp.spec_index(prc_ptr).view().pagetable { post.pt_mp.spec_index(p).locking_thread() is None }
                else if p == pre.prc_mp.spec_index(source).view().pagetable { !(post.pt_mp.spec_index(p).locking_thread() is Write) }
                else { post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> if pre.prc_mp.spec_index(prc_ptr).view().iommu_table == Some(p) { post.it_mp.spec_index(p).locking_thread() is None }
                else { post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread() },
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let post_u = kernel_k_to_kernel_u(*post);
            let mode = LockStateU::Unlocked;
            let lock = post_u.process_map[source].pagetable->Some_0.lock_state;
            let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks;
            let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pagetable).lower.pagetable_window_locks;
            let unlocked = old_u.process_map.insert(source, ProcessU {
                pagetable: Some(PageTableU { lock_state: lock, pagetable_window_locks: source_windows, ..old_u.process_map[source].pagetable->Some_0 }), ..old_u.process_map[source]
            }).insert(prc_ptr, ProcessU {
                lock_state: mode, pagetable: Some(PageTableU { lock_state: mode, pagetable_window_locks: child_windows, ..old_u.process_map[prc_ptr].pagetable->Some_0 }),
                iommu_table: match old_u.process_map[prc_ptr].iommu_table { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
                ..old_u.process_map[prc_ptr]
            });
            let process = unlocked.spec_index(prc_ptr);
            post_u.process_map == unlocked.insert(prc_ptr, ProcessU { owned_threads: process.owned_threads.push(new_thrd_ptr), ..process })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let mode = LockStateU::Unlocked;
    let lock = post_u.process_map[source].pagetable->Some_0.lock_state;
    let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks;
    let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pagetable).lower.pagetable_window_locks;
    let unlocked = old_u.process_map.insert(source, ProcessU {
        pagetable: Some(PageTableU { lock_state: lock, pagetable_window_locks: source_windows, ..old_u.process_map[source].pagetable->Some_0 }), ..old_u.process_map[source]
    }).insert(prc_ptr, ProcessU {
        lock_state: mode, pagetable: Some(PageTableU { lock_state: mode, pagetable_window_locks: child_windows, ..old_u.process_map[prc_ptr].pagetable->Some_0 }),
        iommu_table: match old_u.process_map[prc_ptr].iommu_table { Some(t) => Some(PageTableU { lock_state: mode, ..t }), None => None },
        ..old_u.process_map[prc_ptr]
    });
    let process = unlocked.spec_index(prc_ptr);
    assert_maps_equal!(post_u.process_map, unlocked.insert(prc_ptr, ProcessU { owned_threads: process.owned_threads.push(new_thrd_ptr), ..process }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(kernel_new_thread_fields); reveal(kernel_pagetable_nonlock_fields_unchanged);
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, prc_ptr);
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source);
        assert(post.prc_mp.spec_index(prc_ptr).view().pagetable == pre.prc_mp.spec_index(prc_ptr).view().pagetable);
        assert(post.prc_mp.spec_index(source).view().pagetable == pre.prc_mp.spec_index(source).view().pagetable);
    });
}
} // verus!
