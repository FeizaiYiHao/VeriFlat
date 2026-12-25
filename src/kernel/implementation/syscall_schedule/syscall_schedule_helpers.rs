use vstd::prelude::*;
use crate::*;
use super::syscall_schedule_spec::*;
use super::syscall_schedule_trace::*;
use super::syscall_schedule_switch_unlock::schedule_switch_release_locks;
#[cfg(verus_keep_ghost)]
use super::syscall_schedule_eof::scheduler_context_switch_eof;

verus! {
/// Finish of the switch to the shard head `next_thread` on `cpu_id` once the cpu, shard, and threads are committed from
/// `switch_k`, which is `entry_k` with the `(cpu_id, pcid)` needflush cell write-locked unless `same`: close the kernel invariant,
/// release every lock, and record the context-switch step that starts at the snapshot of `steps`.
pub(super) fn schedule_switch_unlock_and_record(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr,
    next_thread: RwLockThreadPtr, current_process: Option<RwLockProcessPtr>, current_thread: Option<RwLockThreadPtr>, pcid: Pcid, same: bool,
    process_lock_perm: Option<Tracked<LockPerm>>, current_thread_lock_perm: Option<Tracked<LockPerm>>, Tracked(scheduler_lock_perm): Tracked<LockPerm>,
    Tracked(next_lock_perm): Tracked<LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(needflush_perm): Tracked<Option<LockPerm>>,
    Ghost(entry_k): Ghost<KernelK>, Ghost(switch_k): Ghost<KernelK>,
)
    requires
        entry_k == (KernelK { cpu_arr: entry_k.cpu_arr, cpu_op: entry_k.cpu_op, prc_mp: entry_k.prc_mp, thrd_mp: entry_k.thrd_mp, sched_mp: entry_k.sched_mp, ..old(steps).snapshot_k() }),
        entry_k.cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        entry_k.cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        !(old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is User),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view().fp_on == entry_k.cpu_arr.spec_index(cpu_id).view().view().view().fp_on,
        entry_k.sched_mp.unchanged_except(&old(steps).snapshot_k().sched_mp, sched_ptr),
        scheduler_shards_of(entry_k.sched_mp.spec_index(sched_ptr)) == scheduler_shards_of(old(steps).snapshot_k().sched_mp.spec_index(sched_ptr)),
        forall|p: RwLockProcessPtr| #![trigger entry_k.prc_mp.spec_index(p)]
            old(steps).snapshot_k().prc_mp.dom().contains(p) ==> if current_process == Some(p) {
                old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() is None
            } else { entry_k.prc_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() },
        forall|t: RwLockThreadPtr| #![trigger entry_k.thrd_mp.spec_index(t)]
            old(steps).snapshot_k().thrd_mp.dom().contains(t) ==> if current_thread == Some(t) || t == next_thread {
                old(steps).snapshot_k().thrd_mp.spec_index(t).locking_thread() is None
            } else { entry_k.thrd_mp.spec_index(t).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(t).locking_thread() },
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &entry_k),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, entry_k.edp_mp),
        entry_k.irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
        entry_k.irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
        entry_k.cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
        entry_k.iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &entry_k),
        switch_k.inv(),
        switch_k == (KernelK { pcid_needflush: switch_k.pcid_needflush, ..entry_k }),
        forall|c: CpuId, p: Pcid| #![trigger switch_k.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p)
            ==> switch_k.pcid_needflush.spec_index(c, p).view() == entry_k.pcid_needflush.spec_index(c, p).view(),
        pcid == entry_k.prc_mp.spec_index(entry_k.thrd_mp.spec_index(next_thread).view().owning_prc).view_rodata().view().pcid,
        pcid_valid(pcid),
        index_valid(NUM_CPUS, cpu_id),
        {
            let cpu = entry_k.cpu_arr.spec_index(cpu_id).view().view().view();
            &&& !(cpu.state is Off)
            &&& cpu.current_prc == current_process
            &&& cpu.current_thrd == current_thread
            &&& entry_k.ctn_mp.dom().contains(cpu.owning_ctn)
            &&& entry_k.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr == sched_ptr
            &&& entry_k.sched_mp.spec_index(sched_ptr).owning_ctn == cpu.owning_ctn
            &&& entry_k.thrd_mp.spec_index(next_thread).view().owning_ctn == cpu.owning_ctn
        },
        current_process is Some == current_thread is Some,
        current_process is Some == process_lock_perm is Some,
        current_thread is Some == current_thread_lock_perm is Some,
        current_thread is Some ==> current_thread.unwrap() != next_thread,
        entry_k.sched_mp.dom().contains(sched_ptr),
        current_process is Some ==> {
            let prc_ptr = current_process.unwrap();
            &&& entry_k.prc_mp.dom().contains(prc_ptr)
            &&& !entry_k.prc_mp.spec_index(prc_ptr).being_killed()
            &&& entry_k.prc_mp.spec_index(prc_ptr).view().state.view() is Running || entry_k.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie
        },
        current_thread is Some ==> {
            let thrd_ptr = current_thread.unwrap();
            let queue_before = entry_k.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& entry_k.thrd_mp.dom().contains(thrd_ptr)
            &&& !entry_k.thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& entry_k.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
            &&& entry_k.thrd_mp.spec_index(thrd_ptr).view().owning_prc == current_process.unwrap()
            &&& entry_k.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
            &&& entry_k.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
            &&& entry_k.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
            &&& entry_k.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
            &&& !queue_before.map().remove(entry_k.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(entry_k.thrd_mp.spec_index(thrd_ptr).view().sched_linkedlist_node.addr())
        },
        entry_k.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0,
        entry_k.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view()[0] == next_thread,
        entry_k.thrd_mp.dom().contains(next_thread),
        !entry_k.thrd_mp.spec_index(next_thread).being_killed(),
        entry_k.thrd_mp.spec_index(next_thread).view().state is SCHEDULED,
        entry_k.thrd_mp.spec_index(next_thread).view().free_quota_pending_empty(),
        entry_k.thrd_mp.spec_index(next_thread).view().temp_alloc_empty(),
        entry_k.thrd_mp.spec_index(next_thread).view().reserved_pcid.view() is None,
        entry_k.thrd_mp.spec_index(next_thread).view().syscall_progress.view() is None,
        entry_k.prc_mp.dom().contains(entry_k.thrd_mp.spec_index(next_thread).view().owning_prc),
        scheduler_context_switch_eof_transition_framing(switch_k, *old(krnl), cpu_id, sched_ptr, next_thread),
        old(krnl).cpu_arr.inv(),
        old(krnl).cpu_tlb.inv(),
        old(krnl).pcid_needflush.inv(),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].inv(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_map.inv(),
        old(krnl).sched_mp.perms_wf(),
        old(krnl).sched_mp.spec_index(sched_ptr).shards.inv(),
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
        *old(krnl) == (KernelK {
            cpu_arr: old(krnl).cpu_arr, pcid_needflush: old(krnl).pcid_needflush, cpu_hw_cr3_pcid: old(krnl).cpu_hw_cr3_pcid, sched_mp: old(krnl).sched_mp, thrd_mp: old(krnl).thrd_mp,
            cpu_tlb: old(krnl).cpu_tlb, cpu_trap_frame: old(krnl).cpu_trap_frame, cpu_fp: old(krnl).cpu_fp, ..switch_k
        }),
        old(krnl).thrd_mp.dom() == entry_k.thrd_mp.dom(),
        old(krnl).sched_mp.dom().contains(sched_ptr),
        !same ==> old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        !old(krnl).thrd_mp.spec_index(next_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(next_thread).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(next_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(next_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(next_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(next_thread).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(next_thread).view().exited.view(),
        current_thread is Some ==> {
            let thrd_ptr = current_thread.unwrap();
            &&& !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::SCHEDULED { cpu_id })
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
            &&& !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view()
        },
        cpu_id == old(lctx).cpu_id(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).pcid_needflush_lock_map().dom() =~= if same { Set::empty() } else { set![(cpu_id, pcid)] },
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom() =~= match current_process {
            Some(ptr) => set![ptr],
            None => Set::empty(),
        },
        old(lctx).thread_lock_map().dom() =~= match current_thread {
            Some(ptr) => set![ptr, next_thread],
            None => set![next_thread],
        },
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom() =~= set![(sched_ptr, cpu_id)],
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        !same ==> {
            &&& typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write)
            &&& needflush_perm matches Some(perm) && perm.state() is WriteLock && perm.thread_id() == old(lctx).thread_id()
            &&& needflush_perm.unwrap().token() == old(krnl).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id
        },
        current_process is Some ==> {
            let prc_ptr = current_process.unwrap();
            let perm = process_lock_perm.unwrap().view();
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write)
            &&& perm.state() is WriteLock
            &&& perm.thread_id() == old(lctx).thread_id()
            &&& perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id
        },
        current_thread is Some ==> {
            let thrd_ptr = current_thread.unwrap();
            let perm = current_thread_lock_perm.unwrap().view();
            &&& typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write)
            &&& perm.state() is WriteLock
            &&& perm.thread_id() == old(lctx).thread_id()
            &&& perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id
        },
        typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        scheduler_lock_perm.state() is WriteLock,
        scheduler_lock_perm.thread_id() == old(lctx).thread_id(),
        scheduler_lock_perm.token() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), next_thread, TypedLockMode::Write),
        next_lock_perm.state() is WriteLock,
        next_lock_perm.thread_id() == old(lctx).thread_id(),
        next_lock_perm.token() == old(krnl).thrd_mp.spec_index(next_thread).locking_thread()->Write_lock_id,
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
        schedule_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()),
            kernel_k_to_kernel_u(*final(krnl)), cpu_id, true, context_switch_flushed_pcid(entry_k, cpu_id, next_thread)),
        forall|other_cpu: CpuId| #![trigger final(krnl).cpu_arr.spec_index(other_cpu)]
            index_valid(NUM_CPUS, other_cpu) && other_cpu != cpu_id ==> final(krnl).cpu_arr.spec_index(other_cpu).view().view().view() == entry_k.cpu_arr.spec_index(other_cpu).view().view().view(),
        {
            let next_process = entry_k.thrd_mp.spec_index(next_thread).view().owning_prc;
            let shards = scheduler_shards_of(entry_k.sched_mp.spec_index(sched_ptr));
            let queue = shards[cpu_id as int];
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(next_process)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(next_thread)
            &&& final(krnl).thrd_mp.spec_index(next_thread).view().state == (ThreadState::RUNNING { cpu_id })
            &&& final(krnl).thrd_mp.spec_index(next_thread).view().pending_ret is None
            &&& final(krnl).cpu_trap_frame.view().view()[cpu_id].value() == entry_k.thrd_mp.spec_index(next_thread).view().trap_frame.view()->Some_0
            &&& scheduler_shards_of(final(krnl).sched_mp.spec_index(sched_ptr)) == shards.update(cpu_id as int, match current_thread { Some(ptr) => queue.skip(1).push(ptr), None => queue.skip(1) })
            &&& (current_thread is Some ==> {
                let prev = current_thread.unwrap();
                &&& final(krnl).thrd_mp.spec_index(prev).view().state == (ThreadState::SCHEDULED { cpu_id })
                &&& final(krnl).thrd_mp.spec_index(prev).view().trap_frame.view() == Some(entry_k.cpu_trap_frame.view().view()[cpu_id].value())
            })
        },
{
    proof {
        assert({
            &&& old(steps).snapshot_k().prc_mp.dom() == entry_k.prc_mp.dom()
            &&& (current_process is Some ==> !old(steps).snapshot_k().prc_mp.spec_index(current_process.unwrap()).being_killed())
        }) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_process_nonlock_fields_unchanged); };
        scheduler_shards_of_implies_shard_queue_at(entry_k.sched_mp.spec_index(sched_ptr), cpu_id);
        cpu_op_wf_at(switch_k.cpu_op.view().view(), switch_k.cpu_arr, cpu_id); scheduler_context_switch_eof(switch_k, *krnl, cpu_id, sched_ptr, next_thread);
    }
    schedule_switch_release_locks(krnl, Tracked(&mut *lctx), cpu_id, sched_ptr, next_thread, current_process, current_thread, pcid, same, process_lock_perm,
        current_thread_lock_perm, Tracked(scheduler_lock_perm), Tracked(next_lock_perm), Tracked(cpu_lock_perm), Tracked(needflush_perm));
    proof {
        let ghost flushed_pcid = context_switch_flushed_pcid(entry_k, cpu_id, next_thread);
        let ghost switch_before = steps.view();
        assert(kernel_context_switch_fields(&steps.snapshot_k(), &*krnl, cpu_id, next_thread, flushed_pcid)) by {
            assert(krnl.cpu_op.view().view() =~= steps.snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::Trap));
            process_cpu_wf_at(switch_k.prc_mp, switch_k.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(switch_k.thrd_mp, switch_k.cpu_arr, cpu_id); cpu_fp_wf_at(switch_k.cpu_fp.view().view(), switch_k.cpu_arr, cpu_id);
            if let Some(t) = current_thread { thread_cpu_wf_thread_at(switch_k.thrd_mp, switch_k.cpu_arr, t); }
            process_pcid_counter_wf_process_at(switch_k.ctn_mp, switch_k.prc_mp, switch_k.pcid_counters_mp, entry_k.thrd_mp.spec_index(next_thread).view().owning_prc);
            process_objects_wf_at(switch_k.prc_mp, entry_k.thrd_mp.spec_index(next_thread).view().owning_prc);
            reveal(kernel_context_switch_fields); reveal(scheduler_context_switch_eof_transition_framing);
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
            reveal(kernel_process_nonlock_fields_unchanged); broadcast use kernel_process_nonlock_fields_unchanged_transitive;
        };
        steps.end_kernel_step_context_switch(&*krnl, &*lctx, cpu_id, next_thread, flushed_pcid);
        assert(schedule_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, true, flushed_pcid)) by {
            schedule_step_from_u(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, next_thread, flushed_pcid);
            schedule_trace_switch_step(&*steps, switch_before, kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*krnl), cpu_id, flushed_pcid);
        };
    }
}
} // verus!
