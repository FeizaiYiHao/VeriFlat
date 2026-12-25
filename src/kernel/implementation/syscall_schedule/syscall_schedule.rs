use vstd::prelude::*;
use crate::*;
use super::syscall_schedule_spec::*;
use super::syscall_schedule_trace::*;
use super::syscall_schedule_helpers::schedule_switch_unlock_and_record;
use super::syscall_schedule_switch_helpers::{schedule_switch_read_target, schedule_switch_commit};
use super::syscall_schedule_lock_helpers::{schedule_lock_current_and_shard, schedule_lock_queue_head, schedule_continue};

verus! {
pub enum ScheduleResult {
    Idle,
    Continue,
    /// The step could not look: the cpu carries a killer's mark, or the cpu is Idle and the head of its shard is a marked
    /// thread. The killer drops the mark or dequeues the head later; the caller looks again.
    Refused,
    /// The trap-return layer encodes this pending IPC result in the restored registers.
    Switched { thrd_ptr: RwLockThreadPtr, syscall_return: Option<RetValueType> },
}

pub(crate) proof fn schedule_current_cpu_references_wf(krnl: &KernelK, cpu_id: CpuId)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
    ensures
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
            let ctn_ptr = cpu.owning_ctn;
            let current_process = cpu.current_prc;
            let current_thread = cpu.current_thrd;
            &&& krnl.ctn_mp.dom().contains(ctn_ptr)
            &&& krnl.ctn_mp.spec_index(ctn_ptr).is_init()
            &&& krnl.ctn_mp.view().spec_index(ctn_ptr).is_init()
            &&& krnl.ctn_mp.view().spec_index(ctn_ptr).addr() == ctn_ptr
            &&& (current_process is Some ==> krnl.prc_mp.dom().contains(current_process.unwrap()))
            &&& (current_process is Some == current_thread is Some)
            &&& (current_process is Some ==> cpu.state is Running)
            &&& (current_process is Some ==> krnl.prc_mp.spec_index(current_process.unwrap()).view_rodata().view().owning_ctn == ctn_ptr)
            &&& (current_process is Some ==> {
                &&& krnl.prc_mp.spec_index(current_process.unwrap()).view_rodata().view().ctn_depth == cpu.ctn_depth
                &&& krnl.prc_mp.spec_index(current_process.unwrap()).view_rodata().view().depth == cpu.prc_depth
            })
            &&& (current_thread is Some ==> {
                let ptr = current_thread.unwrap();
                &&& krnl.thrd_mp.dom().contains(ptr)
                &&& krnl.thrd_mp.spec_index(ptr).view().ctn_depth == cpu.ctn_depth
                &&& krnl.thrd_mp.spec_index(ptr).view().prc_depth == cpu.prc_depth
                &&& krnl.thrd_mp.spec_index(ptr).view().state == (ThreadState::RUNNING { cpu_id })
                &&& krnl.thrd_mp.spec_index(ptr).view().owning_prc == current_process.unwrap()
                &&& krnl.thrd_mp.spec_index(ptr).view().owning_ctn == ctn_ptr
                &&& krnl.prc_mp.spec_index(current_process.unwrap()).view().owned_thrds.view().contains(ptr)
            })
        },
{
    let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
    cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
    container_objects_wf_at(krnl.ctn_mp, cpu.owning_ctn); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
    if cpu.current_thrd is Some { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, cpu.current_thrd.unwrap()); process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(cpu.current_thrd.unwrap()).view().owning_prc, cpu.current_thrd.unwrap()); }
    if cpu.current_prc is Some { container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, cpu.current_prc.unwrap()); }
}

fn schedule_switch_to_queue_head(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr, current_process: Option<RwLockProcessPtr>,
    current_thread: Option<RwLockThreadPtr>, process_lock_perm: Option<Tracked<LockPerm>>, current_thread_lock_perm: Option<Tracked<LockPerm>>,
    scheduler_lock_perm: Tracked<LockPerm>, next_lock_perm: Tracked<LockPerm>, cpu_lock_perm: Tracked<LockPerm>,
) -> (syscall_return: Option<RetValueType>)
    requires
        old(krnl).inv(),
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, sched_mp: old(krnl).sched_mp, ..old(steps).snapshot_k() }),
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        !(old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is User),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view().fp_on == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().fp_on,
        old(krnl).sched_mp.unchanged_except(&old(steps).snapshot_k().sched_mp, sched_ptr),
        scheduler_shards_of(old(krnl).sched_mp.spec_index(sched_ptr)) == scheduler_shards_of(old(steps).snapshot_k().sched_mp.spec_index(sched_ptr)),
        forall|p: RwLockProcessPtr| #![trigger old(krnl).prc_mp.spec_index(p)]
            old(steps).snapshot_k().prc_mp.dom().contains(p) ==> if current_process == Some(p) {
                old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() is None
            } else { old(krnl).prc_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() },
        forall|t: RwLockThreadPtr| #![trigger old(krnl).thrd_mp.spec_index(t)]
            old(steps).snapshot_k().thrd_mp.dom().contains(t) ==> if current_thread == Some(t) || t == next_thread {
                old(steps).snapshot_k().thrd_mp.spec_index(t).locking_thread() is None
            } else { old(krnl).thrd_mp.spec_index(t).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(t).locking_thread() },
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
        old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
        old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
        old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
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
        cpu_lock_perm.view().state() is WriteLock,
        cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        {
            let cpu = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            &&& !(cpu.state is Off)
            &&& cpu.current_prc == current_process
            &&& cpu.current_thrd == current_thread
            &&& old(krnl).ctn_mp.dom().contains(cpu.owning_ctn)
            &&& old(krnl).ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr == sched_ptr
        },
        current_process is Some == current_thread is Some,
        current_process is Some == process_lock_perm is Some,
        current_thread is Some == current_thread_lock_perm is Some,
        current_thread is Some ==> current_thread.unwrap() != next_thread,
        old(krnl).sched_mp.dom().contains(sched_ptr),
        current_process is Some ==> {
            let prc_ptr = current_process.unwrap();
            let perm = process_lock_perm.unwrap().view();
            &&& old(krnl).prc_mp.dom().contains(prc_ptr)
            &&& !old(krnl).prc_mp.spec_index(prc_ptr).being_killed()
            &&& old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie
            &&& typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write)
            &&& perm.state() is WriteLock
            &&& perm.thread_id() == old(lctx).thread_id()
            &&& perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id
        },
        current_thread is Some ==> {
            let thrd_ptr = current_thread.unwrap();
            let perm = current_thread_lock_perm.unwrap().view();
            &&& old(krnl).thrd_mp.dom().contains(thrd_ptr)
            &&& !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == current_process.unwrap()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
            &&& !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view()
            &&& typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write)
            &&& perm.state() is WriteLock
            &&& perm.thread_id() == old(lctx).thread_id()
            &&& perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id
        },
        current_thread is Some ==> {
            &&& !old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().contains(current_thread.unwrap())
            &&& old(krnl).prc_mp.spec_index(current_process.unwrap()).view().owned_thrds.view().contains(current_thread.unwrap())
        },
        typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        scheduler_lock_perm.view().state() is WriteLock,
        scheduler_lock_perm.view().thread_id() == old(lctx).thread_id(),
        scheduler_lock_perm.view().token() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0,
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view()[0] == next_thread,
        old(krnl).thrd_mp.dom().contains(next_thread),
        !old(krnl).thrd_mp.spec_index(next_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(next_thread).view().state is SCHEDULED,
        old(krnl).thrd_mp.spec_index(next_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(next_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(next_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(next_thread).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(next_thread).view().exited.view(),
        old(krnl).thrd_mp.spec_index(next_thread).view().owning_ctn == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), next_thread, TypedLockMode::Write),
        next_lock_perm.view().state() is WriteLock,
        next_lock_perm.view().thread_id() == old(lctx).thread_id(),
        next_lock_perm.view().token() == old(krnl).thrd_mp.spec_index(next_thread).locking_thread()->Write_lock_id,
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
            kernel_k_to_kernel_u(*final(krnl)), cpu_id, true, context_switch_flushed_pcid(*old(krnl), cpu_id, next_thread)),
        forall|other_cpu_id: CpuId| #![trigger final(krnl).cpu_arr.spec_index(other_cpu_id)]
            index_valid(NUM_CPUS, other_cpu_id) && other_cpu_id != cpu_id ==> final(krnl).cpu_arr.spec_index(other_cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(other_cpu_id).view().view().view(),
        {
            let next_process = old(krnl).thrd_mp.spec_index(next_thread).view().owning_prc;
            let cpu = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            let shards = scheduler_shards_of(old(krnl).sched_mp.spec_index(sched_ptr));
            let queue = shards[cpu_id as int];
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(next_process)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(next_thread)
            &&& final(krnl).thrd_mp.spec_index(next_thread).view().state == (ThreadState::RUNNING { cpu_id })
            &&& final(krnl).cpu_trap_frame.view().view()[cpu_id].value() == old(krnl).thrd_mp.spec_index(next_thread).view().trap_frame.view()->Some_0
            &&& syscall_return == old(krnl).thrd_mp.spec_index(next_thread).view().pending_ret
            &&& final(krnl).thrd_mp.spec_index(next_thread).view().pending_ret is None
            &&& scheduler_shards_of(final(krnl).sched_mp.spec_index(sched_ptr)) == shards.update(cpu_id as int, match current_thread { Some(ptr) => queue.skip(1).push(ptr), None => queue.skip(1) })
            &&& (current_thread is Some ==> {
                let prev = current_thread.unwrap();
                &&& final(krnl).thrd_mp.spec_index(prev).view().state == (ThreadState::SCHEDULED { cpu_id })
                &&& final(krnl).thrd_mp.spec_index(prev).view().trap_frame.view() == Some(old(krnl).cpu_trap_frame.view().view()[cpu_id].value())
            })
        },
{
    assert(!old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); };
    assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
        cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
    };
    let tracked scheduler_lock_perm = scheduler_lock_perm.get();
    let tracked next_lock_perm = next_lock_perm.get();
    let tracked cpu_lock_perm = cpu_lock_perm.get();
    let (next_process, next_pagetable, cr3, pcid, depth) = schedule_switch_read_target(&*krnl, Tracked(&*lctx), cpu_id, sched_ptr, next_thread, Tracked(&scheduler_lock_perm), Tracked(&next_lock_perm));
    let same = match current_process { Some(prc_ptr) => prc_ptr == next_process, None => false };
    let tracked mut needflush_perm: Option<LockPerm> = None;
    if !same {
        let Tracked(perm) = krnl.wlock_pcid_needflush(cpu_id, pcid, Tracked(&mut *lctx));
        proof { needflush_perm = Some(perm); }
    }
    let ghost before_switch = *krnl;
    let syscall_return = schedule_switch_commit(krnl, Tracked(&mut *lctx), cpu_id, sched_ptr, next_thread, current_thread, next_process, next_pagetable, cr3, pcid, depth,
        same, &current_thread_lock_perm, Tracked(&scheduler_lock_perm), Tracked(&next_lock_perm), Tracked(&cpu_lock_perm), Tracked(&needflush_perm));
    schedule_switch_unlock_and_record(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, sched_ptr, next_thread, current_process, current_thread, pcid, same,
        process_lock_perm, current_thread_lock_perm, Tracked(scheduler_lock_perm), Tracked(next_lock_perm), Tracked(cpu_lock_perm), Tracked(needflush_perm),
        Ghost(*old(krnl)), Ghost(before_switch));
    syscall_return
}

/// Timer entry for a user context or the idle loop. Kernel execution is not
/// preemptible; the entry layer binds `lctx` to this CPU and restores the trap frame of the thread it runs.
pub fn syscall_schedule(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId) -> (ret: ScheduleResult)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap || old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Idle,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        schedule_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id, ret is Switched,
            if ret is Switched { context_switch_flushed_pcid(*old(krnl), cpu_id, ret->Switched_thrd_ptr) } else { None }),
        ret == schedule_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id),
        (ret is Switched) == {
            let cpu = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            let sched_ptr = old(krnl).ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr;
            let queue = scheduler_shards_of(old(krnl).sched_mp.spec_index(sched_ptr)).spec_index(cpu_id as int);
            &&& !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& (cpu.current_prc is Some ==> !old(krnl).prc_mp.spec_index(cpu.current_prc->Some_0).being_killed() && !old(krnl).thrd_mp.spec_index(cpu.current_thrd->Some_0).being_killed())
            &&& queue.len() > 0
            &&& !old(krnl).thrd_mp.spec_index(queue.spec_index(0)).being_killed()
        },
        ret is Idle ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Idle,
        ret is Refused ==> old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() || final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Idle,
        ret is Continue ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        !(ret is Switched) ==> {
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view()
        },
        forall|other_cpu_id: CpuId| #![trigger final(krnl).cpu_arr.spec_index(other_cpu_id)]
            index_valid(NUM_CPUS, other_cpu_id) && other_cpu_id != cpu_id ==> final(krnl).cpu_arr.spec_index(other_cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(other_cpu_id).view().view().view(),
        ret is Switched ==> {
            let next_thrd_ptr = ret->Switched_thrd_ptr;
            let cpu = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            let sched_ptr = old(krnl).ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr;
            let shards = scheduler_shards_of(old(krnl).sched_mp.spec_index(sched_ptr));
            let queue = shards.spec_index(cpu_id as int);
            &&& next_thrd_ptr == queue.spec_index(0)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(next_thrd_ptr)
            &&& final(krnl).thrd_mp.spec_index(next_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
            &&& final(krnl).cpu_trap_frame.view().view().spec_index(cpu_id).value() == old(krnl).thrd_mp.spec_index(next_thrd_ptr).view().trap_frame.view()->Some_0
            &&& ret->Switched_syscall_return == old(krnl).thrd_mp.spec_index(next_thrd_ptr).view().pending_ret
            &&& final(krnl).thrd_mp.spec_index(next_thrd_ptr).view().pending_ret is None
            &&& scheduler_shards_of(final(krnl).sched_mp.spec_index(sched_ptr)) == shards.update(cpu_id as int, match cpu.current_thrd { Some(thrd_ptr) => queue.skip(1).push(thrd_ptr), None => queue.skip(1) })
            &&& (cpu.current_thrd is Some ==> {
                let prev_thrd_ptr = cpu.current_thrd->Some_0;
                &&& final(krnl).thrd_mp.spec_index(prev_thrd_ptr).view().state == (ThreadState::SCHEDULED { cpu_id })
                &&& final(krnl).thrd_mp.spec_index(prev_thrd_ptr).view().trap_frame.view() == Some(old(krnl).cpu_trap_frame.view().view().spec_index(cpu_id).value())
            })
        },
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    proof { steps.rebase_snapshot_k_if_unchanged(&*krnl); }

    let cpu_lock_res = krnl.wlock_own_cpu(cpu_id, Tracked(&mut *lctx));
    if cpu_lock_res.is_none() {
        proof {
            no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx); enter_kernel_view_release_preserving_lock_alignments(&*krnl, lctx);
            schedule_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id);
            assert(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running) by { thread_cpu_wf_killed_cpu_at(old(krnl).thrd_mp, old(krnl).cpu_arr, cpu_id); };
            schedule_result_from_k(old(krnl), cpu_id, ScheduleResult::Refused);
        }
        return ScheduleResult::Refused;
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    proof {
        assert(old(krnl).cpu_op.view().view()[cpu_id as int] == cpu_op_after_step(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state)) by {
            cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id);
        };
    }
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let state = cpu.state();
    let ctn_ptr = cpu.owning_container();
    let current_process = cpu.current_process();
    let current_thread = cpu.current_thread();
    proof { schedule_current_cpu_references_wf(&*krnl, cpu_id); }
    let sched_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().sched_ptr;
    let locked = schedule_lock_current_and_shard(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, sched_ptr, current_process, current_thread, Tracked(cpu_lock_perm));
    if locked.is_none() {
        proof { schedule_result_from_k(old(krnl), cpu_id, ScheduleResult::Continue); }
        return ScheduleResult::Continue;
    }
    let (process_lock_perm, current_thread_lock_perm, scheduler_lock_perm, cpu_lock_perm) = locked.unwrap();
    let Tracked(scheduler_lock_perm) = scheduler_lock_perm;
    let Tracked(cpu_lock_perm) = cpu_lock_perm;
    proof { scheduler_shards_of_implies_shard_queue_at(old(krnl).sched_mp.spec_index(sched_ptr), cpu_id); }
    let head = schedule_lock_queue_head(krnl, Tracked(&mut *lctx), cpu_id, sched_ptr, current_process, current_thread, Tracked(&scheduler_lock_perm));
    if let Some((next_thread, next_perm)) = head {
        proof { assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; }; }
        proof { assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; }; }
        let syscall_return = schedule_switch_to_queue_head(
            krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, sched_ptr, next_thread, current_process, current_thread,
            process_lock_perm, current_thread_lock_perm, Tracked(scheduler_lock_perm), next_perm, Tracked(cpu_lock_perm),
        );
        proof { schedule_result_from_k(old(krnl), cpu_id, ScheduleResult::Switched { thrd_ptr: next_thread, syscall_return }); }
        return ScheduleResult::Switched { thrd_ptr: next_thread, syscall_return };
    }
    // An Idle cpu whose shard is not empty met a marked head: it could not look behind it.
    let ret = if let CpuState::Idle = state {
        proof {
            scheduler_objects_wf_implies_map_perms_wf(krnl.sched_mp); scheduler_objects_wf_at(krnl.sched_mp, sched_ptr);
            krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf_implies_view_len_eq_len();
        }
        if krnl.sched_mp.borrow_shard_typed(sched_ptr, cpu_id, Ghost(lctx.scheduler_lock_map()), Tracked(&*lctx), Tracked(&scheduler_lock_perm)).queue.len() == 0 {
            ScheduleResult::Idle
        } else {
            ScheduleResult::Refused
        }
    } else { ScheduleResult::Continue };
    proof { assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; }; }
    proof { assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; }; }
    schedule_continue(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, sched_ptr, current_process, current_thread, process_lock_perm, current_thread_lock_perm,
        Tracked(scheduler_lock_perm), Tracked(cpu_lock_perm));
    proof { schedule_result_from_k(old(krnl), cpu_id, ret); }
    ret
}
}
