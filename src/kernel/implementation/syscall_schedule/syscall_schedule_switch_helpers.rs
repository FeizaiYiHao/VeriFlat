use vstd::prelude::*;
use crate::*;
use super::syscall_schedule_spec::*;

verus! {
/// Reads the process, page table, CR3, PCID, and depth that `cpu_id` loads to run `next_thread`, the write-locked head of shard
/// `cpu_id` of `sched_ptr`.
pub(super) fn schedule_switch_read_target(
    krnl: &KernelK, Tracked(lctx): Tracked<&LocalContext>, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr, next_thread: RwLockThreadPtr,
    Tracked(scheduler_lock_perm): Tracked<&LockPerm>, Tracked(next_lock_perm): Tracked<&LockPerm>,
) -> (ret: (RwLockProcessPtr, RwLockPageTableRoot, PageTableRoot, Pcid, usize))
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(krnl, lctx),
        krnl.sched_mp.dom().contains(sched_ptr),
        typed_lock_map_contains_mode(lctx.scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        scheduler_lock_perm.state() is WriteLock,
        scheduler_lock_perm.thread_id() == lctx.thread_id(),
        scheduler_lock_perm.token() == krnl.sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0,
        krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view()[0] == next_thread,
        krnl.thrd_mp.dom().contains(next_thread),
        krnl.thrd_mp.spec_index(next_thread).view().state is SCHEDULED,
        krnl.thrd_mp.spec_index(next_thread).view().owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        krnl.ctn_mp.dom().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn),
        krnl.ctn_mp.spec_index(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn).view_rodata().view().sched_ptr == sched_ptr,
        typed_lock_map_contains_mode(lctx.thread_lock_map(), next_thread, TypedLockMode::Write),
        next_lock_perm.state() is WriteLock,
        next_lock_perm.thread_id() == lctx.thread_id(),
        next_lock_perm.token() == krnl.thrd_mp.spec_index(next_thread).locking_thread()->Write_lock_id,
    ensures
        ret.0 == krnl.thrd_mp.spec_index(next_thread).view().owning_prc,
        krnl.prc_mp.dom().contains(ret.0),
        ret.1 == krnl.prc_mp.spec_index(ret.0).view_rodata().view().pt_ptr,
        ret.2 == krnl.prc_mp.spec_index(ret.0).view_rodata().view().cr3,
        ret.3 == krnl.prc_mp.spec_index(ret.0).view_rodata().view().pcid,
        ret.4 == krnl.prc_mp.spec_index(ret.0).view_rodata().view().depth,
        page_ptr_valid(ret.2),
        pcid_valid(ret.3),
        ret.3 != KERNEL_DEFAULT_PCID,
        krnl.sched_mp.spec_index(sched_ptr).owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn,
        krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.head.unwrap() == krnl.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr(),
{
    proof {
        assert({
            &&& krnl.sched_mp.perms_wf()
            &&& krnl.sched_mp.spec_index(sched_ptr).inv()
            &&& krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf()
            &&& krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() == krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.len()
            &&& krnl.sched_mp.spec_index(sched_ptr).owning_ctn == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn
        }) by {
            scheduler_objects_wf_implies_map_perms_wf(krnl.sched_mp); scheduler_objects_wf_at(krnl.sched_mp, sched_ptr);
            thread_scheduler_wf_shard_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, sched_ptr, cpu_id, next_thread); reveal(LinkedList::wf_value_list);
        };
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, next_thread);
    }
    let thread = krnl.thrd_mp.borrow_typed(next_thread, Ghost(lctx.thread_lock_map()), Tracked(lctx), Tracked(next_lock_perm));
    let next_process = thread.owning_prc;
    assert({
        &&& krnl.prc_mp.dom().contains(next_process)
        &&& !krnl.prc_mp.spec_index(next_process).view().zombie
        &&& krnl.prc_mp.spec_index(next_process).is_init()
        &&& krnl.prc_mp.view().spec_index(next_process).is_init()
        &&& krnl.prc_mp.view().spec_index(next_process).addr() == next_process
    }) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, next_thread); process_objects_wf_at(krnl.prc_mp, next_process); };
    let process = krnl.prc_mp.borrow_rodata(next_process).borrow();
    let next_pagetable = process.pt_ptr;
    let cr3 = process.cr3;
    let pcid = process.pcid;
    let depth = process.depth;
    assert(page_ptr_valid(cr3) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID) by {
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, next_process); process_objects_wf_at(krnl.prc_mp, next_process); pagetable_objects_wf_at(krnl.pt_mp, next_pagetable); process_pcid_counter_wf_process_at(krnl.ctn_mp, krnl.prc_mp, krnl.pcid_counters_mp, next_process);
        krnl.pt_mp.spec_index(next_pagetable).view().higher.table_pages_wf_cr3_at();
    };
    let shard = krnl.sched_mp.borrow_shard_typed(sched_ptr, cpu_id, Ghost(lctx.scheduler_lock_map()), Tracked(lctx), Tracked(scheduler_lock_perm));
    let (next_node, _) = shard.queue.peek_head();
    assert(next_node == krnl.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()) by {
        thread_scheduler_wf_shard_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, sched_ptr, cpu_id, next_thread); thread_scheduler_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, krnl.sched_mp, next_thread);
        reveal(LinkedList::value_list_unique);
        krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf_and_equal_values_implies_equal_addrs(next_node, krnl.thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr());
    };
    (next_process, next_pagetable, cr3, pcid, depth)
}

/// Makes `next_thread` of `next_process` the current thread of `cpu_id`: a thread of the running process (`same`) only becomes the
/// current thread; otherwise the cpu loads the target address space with the `(cpu_id, pcid)` needflush cell write-held.
#[inline(always)]
fn schedule_switch_cpu_to_thread(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, next_thread: RwLockThreadPtr, next_process: RwLockProcessPtr,
    next_pagetable: RwLockPageTableRoot, cr3: PageTableRoot, pcid: Pcid, depth: usize, same: bool, Tracked(cpu_lock_perm): Tracked<&LockPerm>,
    Tracked(needflush_perm): Tracked<&Option<LockPerm>>,
)
    requires
        old(krnl).inv(),
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().wf(),
        !(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Off),
        !same ==> old(krnl).cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu() == cpu_id,
        same == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(next_process)),
        !same ==> {
            &&& typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write)
            &&& old(krnl).pcid_needflush.spec_index(cpu_id, pcid).inv()
            &&& old(krnl).pcid_needflush.inv()
            &&& needflush_perm matches Some(perm) && perm.state() is WriteLock && perm.thread_id() == old(lctx).thread_id()
            &&& needflush_perm.unwrap().token() == old(krnl).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id
        },
        old(krnl).prc_mp.dom().contains(next_process),
        next_pagetable == old(krnl).prc_mp.spec_index(next_process).view_rodata().view().pt_ptr,
        cr3 == old(krnl).prc_mp.spec_index(next_process).view_rodata().view().cr3,
        pcid == old(krnl).prc_mp.spec_index(next_process).view_rodata().view().pcid,
        depth == old(krnl).prc_mp.spec_index(next_process).view_rodata().view().depth,
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        old(krnl).pt_mp.dom().contains(next_pagetable),
        old(krnl).pt_mp.spec_index(next_pagetable).view().higher.cr3 == cr3,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map().insert(cpu_id, TypedHeldLock { lock_id: final(krnl).cpu_arr.lock_id_by_index(cpu_id), mode: TypedLockMode::Write }),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(krnl).cpu_arr.inv(),
        final(krnl).cpu_tlb.inv(),
        final(krnl).pcid_needflush.inv(),
        final(krnl).cpu_hw_cr3_pcid.spec_index(cpu_id as int).inv(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_map.inv(),
        cpu_lock_perm.token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        !same ==> needflush_perm.unwrap().token() == final(krnl).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
        ({
            let pre = *old(krnl);
            let post = *final(krnl);
            let cpu_before = pre.cpu_arr.spec_index(cpu_id).view();
            let cpu_after = post.cpu_arr.spec_index(cpu_id).view();
            let old_cpu = cpu_before.view().view();
            let new_cpu = cpu_after.view().view();
            let dirty = cpu_before.view().tlb_dirty_map().spec_index(pcid);
            let flush = !same && (pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush
                || (dirty is Some && (dirty.unwrap().prc_ptr != next_process || dirty.unwrap().pt_ptr != next_pagetable)));
            let needflush_before = pre.pcid_needflush.spec_index(cpu_id, pcid);
            let needflush_after = post.pcid_needflush.spec_index(cpu_id, pcid);
            &&& post == (KernelK { cpu_arr: post.cpu_arr, pcid_needflush: post.pcid_needflush, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid, cpu_tlb: post.cpu_tlb, ..pre })
            &&& post.cpu_arr.view().len() == pre.cpu_arr.view().len()
            &&& (forall|c: CpuId| #![trigger pre.cpu_arr.spec_index(c)] #![trigger post.cpu_arr.spec_index(c)] index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_arr.spec_index(c) == pre.cpu_arr.spec_index(c))
            &&& cpu_after.is_init() == cpu_before.is_init()
            &&& cpu_after.view_rodata() == cpu_before.view_rodata()
            &&& cpu_after.view_ghost() == cpu_before.view_ghost()
            &&& cpu_after.view().kernel_call_perm() == cpu_before.view().kernel_call_perm()
            &&& cpu_after.being_killed() == cpu_before.being_killed()
            &&& cpu_after.killer_info() == cpu_before.killer_info()
            &&& cpu_after.locking_thread() == cpu_before.locking_thread()
            &&& new_cpu == if same { CpuView { current_thrd: Some(next_thread), ..old_cpu } } else {
                CpuView {
                    state: CpuState::Running, current_prc: Some(next_process), current_thrd: Some(next_thread), current_pt: Some(next_pagetable),
                    current_cr3: cr3, current_pcid: pcid, prc_depth: depth, tlb_dirty_map: new_cpu.tlb_dirty_map, ..old_cpu
                }
            }
            &&& cpu_after.view().wf()
            &&& cpu_after.view().tlb_dirty_map() == if same { cpu_before.view().tlb_dirty_map() } else {
                cpu_before.view().tlb_dirty_map().insert(pcid, Some(ProcessPageTablePair { prc_ptr: next_process, pt_ptr: next_pagetable }))
            }
            &&& needflush_after.view().index() == needflush_before.view().index()
            &&& needflush_after.is_init() == needflush_before.is_init()
            &&& needflush_after.view_rodata() == needflush_before.view_rodata()
            &&& needflush_after.view_ghost() == needflush_before.view_ghost()
            &&& needflush_after.being_killed() == needflush_before.being_killed()
            &&& needflush_after.locking_thread() == needflush_before.locking_thread()
            &&& needflush_after.view() == (PcidNeedFlush { needflush: same && needflush_before.view().needflush, ..needflush_before.view() })
            &&& (forall|c: CpuId, p: Pcid| #![trigger pre.pcid_needflush.spec_index(c, p)] #![trigger post.pcid_needflush.spec_index(c, p)]
                index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p))
            &&& post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu() == pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).owner_cpu()
            &&& post.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() == if same { pre.cpu_hw_cr3_pcid.spec_index(cpu_id as int).view() } else { (cr3, pcid) }
            &&& (forall|c: CpuId| #![trigger pre.cpu_hw_cr3_pcid.spec_index(c as int)] #![trigger post.cpu_hw_cr3_pcid.spec_index(c as int)] index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_hw_cr3_pcid.spec_index(c as int) == pre.cpu_hw_cr3_pcid.spec_index(c as int))
            &&& post.cpu_tlb.view() == if flush { pre.cpu_tlb.view().insert((cpu_id, pcid), post.cpu_tlb.spec_index((cpu_id, pcid))) } else { pre.cpu_tlb.view() }
            &&& post.cpu_tlb.structure_caches() == if flush { pre.cpu_tlb.structure_caches().insert((cpu_id, pcid), post.cpu_tlb.structure_cache((cpu_id, pcid))) } else { pre.cpu_tlb.structure_caches() }
            &&& (forall|c: CpuId, p: Pcid| #![trigger pre.cpu_tlb.spec_index((c, p))] #![trigger post.cpu_tlb.spec_index((c, p))]
                index_valid(NUM_CPUS, c) && pcid_valid(p) && !(flush && c == cpu_id && p == pcid) ==> post.cpu_tlb.spec_index((c, p)) == pre.cpu_tlb.spec_index((c, p)))
            &&& flush ==> single_tlb_subset_of_present_pagetable(post.cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), next_pagetable))
            &&& flush ==> single_structure_cache_subset_of_present_pagetable(post.cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), next_pagetable))
        }),
{
    let ghost pre = *krnl;
    if same {
        proof { pcid_needflush_wf_implies_array_inv(krnl.pcid_needflush); cpu_hw_cr3_pcid_wf_at(krnl.cpu_hw_cr3_pcid, krnl.cpu_arr, krnl.pcid_needflush, krnl.cpu_op.view().view(), cpu_id); }
        krnl.cpu_arr.switch_to_thread_same_process(cpu_id, next_thread, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    } else {
        krnl.cpu_arr.switch_to_thread(cpu_id, next_process, next_thread, next_pagetable, cr3, pcid, depth, &mut krnl.cpu_tlb, &mut krnl.pcid_needflush, &mut krnl.cpu_hw_cr3_pcid,
            Ghost(pre), Tracked(needflush_perm.tracked_borrow()), Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    }
    proof {
        lctx.update_lock_id(KernelObjId::Cpu(cpu_id), old(krnl).cpu_arr.lock_id_by_index(cpu_id), krnl.cpu_arr.lock_id_by_index(cpu_id));
        assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(LockedArray::typed_lock_map_aligned); reveal(LockedArray2D::typed_lock_map_aligned); };
    }
}

/// Switches `cpu_id` from `current_thread`, if any, to `next_thread`, the head of shard `cpu_id` of `sched_ptr`: unless
/// `next_thread` runs in the cpu's current process (`same`), loads the target address space with the `(cpu_id, pcid)`
/// needflush cell write-held; requeues the previous thread at the shard tail with the frame of the cpu's trap-frame slot parked in
/// it, and puts the frame of `next_thread` into that slot.
pub(super) fn schedule_switch_commit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, sched_ptr: RwLockSchedulerPtr,
    next_thread: RwLockThreadPtr, current_thread: Option<RwLockThreadPtr>, next_process: RwLockProcessPtr, next_pagetable: RwLockPageTableRoot,
    cr3: PageTableRoot, pcid: Pcid, depth: usize, same: bool, current_thread_lock_perm: &Option<Tracked<LockPerm>>, Tracked(scheduler_lock_perm): Tracked<&LockPerm>,
    Tracked(next_lock_perm): Tracked<&LockPerm>, Tracked(cpu_lock_perm): Tracked<&LockPerm>, Tracked(needflush_perm): Tracked<&Option<LockPerm>>,
) -> (syscall_return: Option<RetValueType>)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is InStep,
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        !(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Off),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == current_thread,
        !same ==> old(krnl).cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        same == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(next_process)),
        old(lctx).pcid_needflush_lock_map().dom() =~= if same { Set::empty() } else { set![(cpu_id, pcid)] },
        !same ==> {
            &&& typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write)
            &&& old(krnl).pcid_needflush.spec_index(cpu_id, pcid).inv()
            &&& old(krnl).pcid_needflush.inv()
            &&& needflush_perm matches Some(perm) && perm.state() is WriteLock && perm.thread_id() == old(lctx).thread_id()
            &&& needflush_perm.unwrap().token() == old(krnl).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id
        },
        next_process == old(krnl).thrd_mp.spec_index(next_thread).view().owning_prc,
        old(krnl).prc_mp.dom().contains(next_process),
        next_pagetable == old(krnl).prc_mp.spec_index(next_process).view_rodata().view().pt_ptr,
        cr3 == old(krnl).prc_mp.spec_index(next_process).view_rodata().view().cr3,
        pcid == old(krnl).prc_mp.spec_index(next_process).view_rodata().view().pcid,
        depth == old(krnl).prc_mp.spec_index(next_process).view_rodata().view().depth,
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        old(krnl).sched_mp.dom().contains(sched_ptr),
        typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, cpu_id), TypedLockMode::Write),
        scheduler_lock_perm.state() is WriteLock,
        scheduler_lock_perm.thread_id() == old(lctx).thread_id(),
        scheduler_lock_perm.token() == old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() > 0,
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view()[0] == next_thread,
        old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.head.unwrap() == old(krnl).thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr(),
        old(krnl).thrd_mp.dom().contains(next_thread),
        !old(krnl).thrd_mp.spec_index(next_thread).being_killed(),
        old(krnl).thrd_mp.spec_index(next_thread).view().state is SCHEDULED,
        old(krnl).thrd_mp.spec_index(next_thread).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(next_thread).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(next_thread).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(next_thread).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(next_thread).view().exited.view(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), next_thread, TypedLockMode::Write),
        next_lock_perm.state() is WriteLock,
        next_lock_perm.thread_id() == old(lctx).thread_id(),
        next_lock_perm.token() == old(krnl).thrd_mp.spec_index(next_thread).locking_thread()->Write_lock_id,
        current_thread is Some == current_thread_lock_perm is Some,
        current_thread is Some ==> {
            let thrd_ptr = current_thread.unwrap();
            let perm = current_thread_lock_perm.unwrap().view();
            &&& thrd_ptr != next_thread
            &&& old(krnl).thrd_mp.dom().contains(thrd_ptr)
            &&& !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
            &&& old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
            &&& !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view()
            &&& !old(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().contains(thrd_ptr)
            &&& typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write)
            &&& perm.state() is WriteLock
            &&& perm.thread_id() == old(lctx).thread_id()
            &&& perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id
        },
    ensures
        scheduler_context_switch_eof_transition_framing(*old(krnl), *final(krnl), cpu_id, sched_ptr, next_thread),
        *final(krnl) == (KernelK {
            cpu_arr: final(krnl).cpu_arr, pcid_needflush: final(krnl).pcid_needflush, cpu_hw_cr3_pcid: final(krnl).cpu_hw_cr3_pcid, sched_mp: final(krnl).sched_mp, thrd_mp: final(krnl).thrd_mp,
            cpu_tlb: final(krnl).cpu_tlb, cpu_trap_frame: final(krnl).cpu_trap_frame, cpu_fp: final(krnl).cpu_fp, ..*old(krnl)
        }),
        final(krnl).cpu_arr.inv(),
        final(krnl).cpu_tlb.inv(),
        final(krnl).pcid_needflush.inv(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].inv(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().tlb_dirty_map.inv(),
        final(krnl).sched_mp.perms_wf(),
        final(krnl).sched_mp.spec_index(sched_ptr).shards.inv(),
        final(krnl).sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf(),
        final(krnl).thrd_mp.dom() == old(krnl).thrd_mp.dom(),
        final(krnl).sched_mp.dom().contains(sched_ptr),
        !same ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        !final(krnl).thrd_mp.spec_index(next_thread).being_killed(),
        final(krnl).thrd_mp.spec_index(next_thread).view().state == (ThreadState::RUNNING { cpu_id }),
        final(krnl).thrd_mp.spec_index(next_thread).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(next_thread).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(next_thread).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(next_thread).view().syscall_progress.view() is None,
        !final(krnl).thrd_mp.spec_index(next_thread).view().exited.view(),
        current_thread is Some ==> {
            let thrd_ptr = current_thread.unwrap();
            let queue_before = old(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().view().queue;
            &&& !queue_before.map().remove(old(krnl).thrd_mp.spec_index(next_thread).view().sched_linkedlist_node.addr()).dom().contains(old(krnl).thrd_mp.spec_index(thrd_ptr).view().sched_linkedlist_node.addr())
            &&& !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::SCHEDULED { cpu_id })
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
            &&& !final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view()
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write)
            &&& current_thread_lock_perm.unwrap().view().token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id
        },
        syscall_return == old(krnl).thrd_mp.spec_index(next_thread).view().pending_ret,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).cpu_lock_map().dom() == old(lctx).cpu_lock_map().dom(),
        final(lctx).thread_lock_map().dom() == old(lctx).thread_lock_map().dom(),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), next_thread, TypedLockMode::Write),
        cpu_lock_perm.token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        !same ==> needflush_perm.unwrap().token() == final(krnl).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
        scheduler_lock_perm.token() == final(krnl).sched_mp.spec_index(sched_ptr).shards.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        next_lock_perm.token() == final(krnl).thrd_mp.spec_index(next_thread).locking_thread()->Write_lock_id,
{
    proof {
        assert({
            &&& krnl.sched_mp.perms_wf()
            &&& krnl.sched_mp.spec_index(sched_ptr).inv()
            &&& krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf()
            &&& krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.view().len() == krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.len()
        }) by { scheduler_objects_wf_implies_map_perms_wf(krnl.sched_mp); scheduler_objects_wf_at(krnl.sched_mp, sched_ptr); reveal(LinkedList::wf_value_list); };
        thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); thread_objects_wf_at(krnl.thrd_mp, next_thread);
        if current_thread is Some { thread_objects_wf_at(krnl.thrd_mp, current_thread.unwrap()); thread_objects_wf_implies_node_slot_addrs(krnl.thrd_mp, current_thread.unwrap()); }
        cpu_trap_frame_wf_at(krnl.cpu_trap_frame.view().view(), krnl.cpu_arr, cpu_id);
        assert(krnl.cpu_arr.inv()) by { cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); };
        assert({
            &&& krnl.cpu_arr.spec_index(cpu_id).view().is_init()
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().wf()
        }) by { cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id); };
        assert({
            &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().fp_on == (current_thread is Some && krnl.thrd_mp.spec_index(current_thread.unwrap()).view().uses_fp)
            &&& fp_state_wf(krnl.cpu_fp.view().view().spec_index(cpu_id as int))
            &&& page_ptr_valid(next_thread)
            &&& krnl.thrd_mp.spec_index(next_thread).view().fp_area.addr() == thread_fp_area_addr(next_thread)
            &&& current_thread is Some ==> page_ptr_valid(current_thread.unwrap())
        }) by {
            thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); cpu_fp_wf_at(krnl.cpu_fp.view().view(), krnl.cpu_arr, cpu_id); thread_objects_wf_implies_node_slot_addrs(krnl.thrd_mp, next_thread);
            thread_pages_wf_at(krnl.thrd_mp, krnl.pg_arr, next_thread); if current_thread is Some { thread_pages_wf_at(krnl.thrd_mp, krnl.pg_arr, current_thread.unwrap()); }
        };
        assert(krnl.pt_mp.dom().contains(next_pagetable) && krnl.pt_mp.spec_index(next_pagetable).view().higher.cr3 == cr3) by { process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, next_process); };
    }
    schedule_switch_cpu_to_thread(krnl, Tracked(&mut *lctx), cpu_id, next_thread, next_process, next_pagetable, cr3, pcid, depth, same, Tracked(cpu_lock_perm),
        Tracked(needflush_perm));
    let shard = krnl.sched_mp.borrow_mut_shard_typed(sched_ptr, cpu_id, Ghost(lctx.scheduler_lock_map()), Tracked(&*lctx), Tracked(scheduler_lock_perm));
    let (_, node_perm) = shard.queue.pop_head();
    let prev_fp = if let Some(prev) = current_thread {
        let ghost old_prev_lock_id = krnl.thrd_mp.lock_id_by_key(prev);
        let prev_perm = current_thread_lock_perm.as_ref().unwrap();
        let previous = krnl.thrd_mp.borrow_mut_typed(prev, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(prev_perm.borrow()));
        let uses_fp = krnl.cpu_arr.fp_save_own(cpu_id, prev, previous, Tracked(krnl.cpu_fp.borrow()), Tracked(krnl.cpu_op.borrow()), Tracked(&*lctx), Tracked(cpu_lock_perm));
        let tracked prev_frame = krnl.cpu_trap_frame.borrow_mut().take(&*lctx);
        let (addr, perm) = previous.running_to_scheduled(prev, cpu_id, Tracked(prev_frame));
        let shard = krnl.sched_mp.borrow_mut_shard_typed(sched_ptr, cpu_id, Ghost(lctx.scheduler_lock_map()), Tracked(&*lctx), Tracked(scheduler_lock_perm));
        shard.queue.push_tail(addr, perm);
        proof { lctx.update_lock_id(KernelObjId::Thread(prev), old_prev_lock_id, krnl.thrd_mp.lock_id_by_key(prev)); }
        uses_fp
    } else { false };
    let target = krnl.thrd_mp.borrow_mut_typed(next_thread, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(next_lock_perm));
    let (syscall_return, _, Tracked(next_frame)) = target.scheduled_to_running(cpu_id, node_perm);
    krnl.cpu_arr.fp_switch_own(cpu_id, prev_fp, target.uses_fp, next_thread, &target.fp_area, Tracked(krnl.cpu_fp.borrow_mut()), Tracked(krnl.cpu_op.borrow()), Tracked(&*lctx),
        Tracked(cpu_lock_perm));
    proof {
        krnl.cpu_trap_frame.borrow_mut().put(&*lctx, next_frame);
        lctx.update_lock_id(KernelObjId::Thread(next_thread), old(krnl).thrd_mp.lock_id_by_key(next_thread), krnl.thrd_mp.lock_id_by_key(next_thread));
        assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(LockedArray::typed_lock_map_aligned); };
        assert(scheduler_context_switch_eof_transition_framing(*old(krnl), *krnl, cpu_id, sched_ptr, next_thread)) by {
            reveal(scheduler_context_switch_eof_transition_framing); assert(krnl.cpu_trap_frame.view().view() =~= old(krnl).cpu_trap_frame.view().view().insert(cpu_id, krnl.cpu_trap_frame.view().view()[cpu_id]));
        };
    }
    syscall_return
}
} // verus!
