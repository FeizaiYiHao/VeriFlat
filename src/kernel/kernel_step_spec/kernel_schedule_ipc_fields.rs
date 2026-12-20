use vstd::prelude::*;
use crate::*;

verus! {
/// Switching `cpu_id` to `next_thrd_ptr` of the cpu's current process flushes nothing; switching it to another process flushes
/// the `(cpu_id, pcid)` TLB entry of that process's PCID when a flush is pending or the entry is dirty for another process
/// or page table.
pub open spec fn context_switch_flushed_pcid(pre: KernelK, cpu_id: CpuId, next_thrd_ptr: RwLockThreadPtr) -> Option<Pcid> {
    let next_prc_ptr = pre.thrd_mp.spec_index(next_thrd_ptr).view().owning_prc;
    let next_process = pre.prc_mp.spec_index(next_prc_ptr).view_rodata().view();
    let pcid = next_process.pcid;
    let dirty = pre.cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
    if pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(next_prc_ptr) { None }
    else if pre.pcid_needflush.spec_index(cpu_id, pcid).view().needflush || (dirty is Some && (dirty->Some_0.prc_ptr != next_prc_ptr || dirty->Some_0.pt_ptr != next_process.pt_ptr)) { Some(pcid) }
    else { None }
}

#[verifier::opaque]
/// The live head `next_thrd_ptr` of shard `cpu_id` of the CPU's container replaces the live thread running on
/// `cpu_id`, which is requeued at the tail of that shard, and at most the `(cpu_id, flushed_pcid)` TLB entry is flushed,
/// where `flushed_pcid` is the next thread's process's PCID and that process is not the one running on `cpu_id`. The leaving
/// thread's extended registers go to its save area, and the cpu takes the next thread's area or its initial content.
pub open spec fn kernel_context_switch_fields(pre: &KernelK, post: &KernelK, cpu_id: CpuId, next_thrd_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let previous = cpu.current_thrd;
    let next = pre.thrd_mp.spec_index(next_thrd_ptr);
    let next_prc_ptr = next.view().owning_prc;
    let next_pcid = pre.prc_mp.spec_index(next_prc_ptr).view_rodata().view().pcid;
    let run_queue = scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr)).spec_index(cpu_id as int);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().len() == NUM_CPUS
    &&& !(pre.cpu_op.view().view().spec_index(cpu_id as int) is User)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::Trap)
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_fp.view().view() == if next.view().uses_fp { pre.cpu_fp.view().view().update(cpu_id as int, next.view().fp_area.view()) } else if previous is Some && pre.thrd_mp.spec_index(previous->Some_0).view().uses_fp {
        pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state())
    } else { pre.cpu_fp.view().view() }
    &&& post.cpu_trap_frame.view().view().dom() == pre.cpu_trap_frame.view().view().dom().insert(cpu_id)
    &&& post.cpu_trap_frame.view().view().remove(cpu_id) == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).value() == next.view().trap_frame.view()->Some_0
    &&& forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
        pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
        pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
        pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
        }
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
    &&& kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view())
    &&& kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp)
    &&& kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp)
    &&& kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp)
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& post.cpu_tlb.view() == match flushed_pcid {
        Some(pcid) => pre.cpu_tlb.view().insert((cpu_id, pcid), post.cpu_tlb.spec_index((cpu_id, pcid))),
        None => pre.cpu_tlb.view(),
    }
    &&& post.cpu_tlb.structure_caches() == match flushed_pcid {
        Some(pcid) => pre.cpu_tlb.structure_caches().insert((cpu_id, pcid), post.cpu_tlb.structure_cache((cpu_id, pcid))),
        None => pre.cpu_tlb.structure_caches(),
    }
    &&& flushed_pcid matches Some(pcid) ==> cpu_tlb_subset_of_cacheable(*post, cpu_id, pcid, post.cpu_tlb.spec_index((cpu_id, pcid)), post.cpu_tlb.structure_cache((cpu_id, pcid)))
    &&& flushed_pcid matches Some(pcid) ==> pcid == pre.prc_mp.spec_index(next_prc_ptr).view_rodata().view().pcid && cpu.current_prc != Some(next_prc_ptr)
    &&& pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, cpu_id, next_pcid)
    &&& flushed_pcid is None ==> !pre.pcid_needflush.spec_index(cpu_id, next_pcid).view().needflush || cpu.current_pcid == next_pcid
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& !(cpu.state is Off)
    &&& pre.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& run_queue.len() > 0
    &&& run_queue.spec_index(0) == next_thrd_ptr
    &&& pre.thrd_mp.dom().contains(next_thrd_ptr)
    &&& next.locking_thread() is None
    &&& !next.being_killed()
    &&& next.view().state is SCHEDULED
    &&& next.view().owning_ctn == cpu.owning_ctn
    &&& pre.prc_mp.dom().contains(next_prc_ptr)
    &&& previous != Some(next_thrd_ptr)
    &&& cpu.current_prc is Some == previous is Some
    &&& (previous is Some ==> {
        let prev = pre.thrd_mp.spec_index(previous->Some_0);
        let prc_ptr = cpu.current_prc->Some_0;
        &&& pre.thrd_mp.dom().contains(previous->Some_0)
        &&& prev.locking_thread() is None
        &&& !prev.being_killed()
        &&& prev.view().state == (ThreadState::RUNNING { cpu_id })
        &&& prev.view().owning_prc == prc_ptr
        &&& pre.prc_mp.dom().contains(prc_ptr)
        &&& pre.prc_mp.spec_index(prc_ptr).locking_thread() is None
        &&& !pre.prc_mp.spec_index(prc_ptr).being_killed()
    })
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            let a = pre.cpu_arr.spec_index(i).value.view().view();
            let b = post.cpu_arr.spec_index(i).value.view().view();
            &&& b.owning_ctn == a.owning_ctn
            &&& b.state == if i == cpu_id { CpuState::Running } else { a.state }
            &&& b.current_prc == if i == cpu_id { Some(next_prc_ptr) } else { a.current_prc }
            &&& b.current_thrd == if i == cpu_id { Some(next_thrd_ptr) } else { a.current_thrd }
            &&& b.current_pcid == if i == cpu_id { next_pcid } else { a.current_pcid }
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|s: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(s)]
        post.sched_mp.dom().contains(s) ==> {
            let queue = scheduler_shards_of(pre.sched_mp.spec_index(s));
            scheduler_shards_of(post.sched_mp.spec_index(s)) == if s == pre.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr {
                queue.update(cpu_id as int, match previous { Some(prev) => queue.spec_index(cpu_id as int).skip(1).push(prev), None => queue.spec_index(cpu_id as int).skip(1) })
            } else { queue }
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            let a = pre.thrd_mp.spec_index(t).view();
            let b = post.thrd_mp.spec_index(t).view();
            &&& b.state == if t == next_thrd_ptr { ThreadState::RUNNING { cpu_id } } else if previous == Some(t) { ThreadState::SCHEDULED { cpu_id } } else { a.state }
            &&& b.caller == a.caller
            &&& b.callee == a.callee
            &&& b.owning_ctn == a.owning_ctn
            &&& b.owning_prc == a.owning_prc
            &&& b.last_cpu == if t == next_thrd_ptr { cpu_id } else { a.last_cpu }
            &&& b.quota_4k == a.quota_4k
            &&& b.quota_2m == a.quota_2m
            &&& b.quota_1g == a.quota_1g
            &&& b.edp_descriptors.view() == a.edp_descriptors.view()
            &&& b.blocking_edp_ptr == a.blocking_edp_ptr
            &&& b.ipc_payload == a.ipc_payload
            &&& b.pager_edp_idx == a.pager_edp_idx
            &&& b.pending_ret == if t == next_thrd_ptr || previous == Some(t) { None } else { a.pending_ret }
            &&& (t == next_thrd_ptr ==> b.trap_frame.is_none())
            &&& (previous == Some(t) ==> b.trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value()))
            &&& (t != next_thrd_ptr && previous != Some(t) ==> b.trap_frame == a.trap_frame)
            &&& b.uses_fp == a.uses_fp
            &&& (previous == Some(t) && a.uses_fp ==> b.fp_area.view() == pre.cpu_fp.view().view().spec_index(cpu_id as int))
            &&& (!(previous == Some(t) && a.uses_fp) ==> b.fp_area == a.fp_area)
            &&& b.syscall_progress.view() == a.syscall_progress.view()
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

#[verifier::opaque]
/// The Idle cpu `cpu_id`, whose own shard is empty, takes the live head `thrd_ptr` of shard `victim_cpu_id`, the lowest
/// other nonempty shard of its container's scheduler, onto shard `cpu_id`; every lock is released again.
pub open spec fn kernel_rebalance_pull_fields(pre: &KernelK, post: &KernelK, cpu_id: CpuId, victim_cpu_id: CpuId, thrd_ptr: RwLockThreadPtr) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let queues = scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr));
    let t = pre.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& index_valid(NUM_CPUS, victim_cpu_id)
    &&& victim_cpu_id != cpu_id
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Idle
    &&& pre.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& queues.spec_index(cpu_id as int).len() == 0
    &&& first_nonempty_shard(queues, 0, cpu_id) == Some(victim_cpu_id)
    &&& queues.spec_index(victim_cpu_id as int).len() > 0
    &&& queues.spec_index(victim_cpu_id as int).spec_index(0) == thrd_ptr
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& t.locking_thread() is None
    &&& !t.being_killed()
    &&& t.view().state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
    &&& t.view().owning_ctn == cpu.owning_ctn
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view() == pre.cpu_arr.spec_index(i).value.view().view()
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& forall|s: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(s)]
        post.sched_mp.dom().contains(s) ==> {
            let q = scheduler_shards_of(pre.sched_mp.spec_index(s));
            scheduler_shards_of(post.sched_mp.spec_index(s)) == if s == pre.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr {
                q.update(victim_cpu_id as int, q.spec_index(victim_cpu_id as int).skip(1)).update(cpu_id as int, q.spec_index(cpu_id as int).push(thrd_ptr))
            } else { q }
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
        pre.thrd_mp.dom().contains(p) ==> {
            &&& post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread()
            &&& post.thrd_mp.spec_index(p).being_killed() == pre.thrd_mp.spec_index(p).being_killed()
            &&& post.thrd_mp.spec_index(p).view() == if p == thrd_ptr {
                Thread { state: ThreadState::SCHEDULED { cpu_id }, ..pre.thrd_mp.spec_index(p).view() }
            } else { pre.thrd_mp.spec_index(p).view() }
        }
}

#[verifier::opaque]
/// The non-Off cpu `cpu_id` takes the live head `thrd_ptr` of shard `victim_cpu_id`, whose cpu is not a non-Off cpu of the
/// cpu's container, onto the tail of shard `cpu_id`; every lock, the cpu sets' included, is released again.
pub open spec fn kernel_rebalance_orphan_pull_fields(pre: &KernelK, post: &KernelK, cpu_id: CpuId, victim_cpu_id: CpuId, thrd_ptr: RwLockThreadPtr) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let victim_cpu = pre.cpu_arr.spec_index(victim_cpu_id).value.view().view();
    let queues = scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr));
    let t = pre.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& index_valid(NUM_CPUS, victim_cpu_id)
    &&& victim_cpu_id != cpu_id
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, sched_mp: post.sched_mp, cpu_set_mp: post.cpu_set_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& !(cpu.state is Off)
    &&& pre.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& !(victim_cpu.owning_ctn == cpu.owning_ctn && !(victim_cpu.state is Off))
    &&& queues.spec_index(victim_cpu_id as int).len() > 0
    &&& queues.spec_index(victim_cpu_id as int).spec_index(0) == thrd_ptr
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& t.locking_thread() is None
    &&& !t.being_killed()
    &&& t.view().state == (ThreadState::SCHEDULED { cpu_id: victim_cpu_id })
    &&& t.view().owning_ctn == cpu.owning_ctn
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view() == pre.cpu_arr.spec_index(i).value.view().view()
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.cpu_set_mp.dom() == pre.cpu_set_mp.dom()
    &&& forall|s: RwLockCpuSetPtr| #![trigger post.cpu_set_mp.spec_index(s)]
        pre.cpu_set_mp.dom().contains(s) ==> {
            &&& post.cpu_set_mp.spec_index(s).locking_thread() == pre.cpu_set_mp.spec_index(s).locking_thread()
            &&& post.cpu_set_mp.spec_index(s).being_killed() == pre.cpu_set_mp.spec_index(s).being_killed()
        }
    &&& forall|s: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(s)]
        post.sched_mp.dom().contains(s) ==> {
            let q = scheduler_shards_of(pre.sched_mp.spec_index(s));
            scheduler_shards_of(post.sched_mp.spec_index(s)) == if s == pre.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().sched_ptr {
                q.update(victim_cpu_id as int, q.spec_index(victim_cpu_id as int).skip(1)).update(cpu_id as int, q.spec_index(cpu_id as int).push(thrd_ptr))
            } else { q }
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
        pre.thrd_mp.dom().contains(p) ==> {
            &&& post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread()
            &&& post.thrd_mp.spec_index(p).being_killed() == pre.thrd_mp.spec_index(p).being_killed()
            &&& post.thrd_mp.spec_index(p).view() == if p == thrd_ptr {
                Thread { state: ThreadState::SCHEDULED { cpu_id }, ..pre.thrd_mp.spec_index(p).view() }
            } else { pre.thrd_mp.spec_index(p).view() }
        }
}

#[verifier::opaque]
/// The live thread running on `cpu_id` blocks on the live endpoint at `edp_idx`, the CPU goes
/// idle, and at most the `(cpu_id, KERNEL_DEFAULT_PCID)` TLB entry is flushed; the thread's extended registers go to its save area
/// and the cpu returns to the initial content.
pub open spec fn kernel_ipc_block_fields(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool,
) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let thread = pre.thrd_mp.spec_index(thrd_ptr);
    let endpoint = pre.edp_mp.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().len() == NUM_CPUS
    &&& !(pre.cpu_op.view().view().spec_index(cpu_id as int) is User)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::Idle)
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_fp.view().view() == if cpu.fp_on { pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state()) } else { pre.cpu_fp.view().view() }
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
        pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
        pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
        pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
        }
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
    &&& kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view())
    &&& kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp)
    &&& kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp)
    &&& kernel_container_nonlock_fields_and_quotas_unchanged(pre, post)
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_tlb.view() == if flushed_default_pcid {
        pre.cpu_tlb.view().insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
    } else { pre.cpu_tlb.view() }
    &&& post.cpu_tlb.structure_caches() == if flushed_default_pcid {
        pre.cpu_tlb.structure_caches().insert((cpu_id, KERNEL_DEFAULT_PCID), post.cpu_tlb.structure_cache((cpu_id, KERNEL_DEFAULT_PCID)))
    } else { pre.cpu_tlb.structure_caches() }
    &&& pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, cpu_id, KERNEL_DEFAULT_PCID)
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& cpu.current_prc == Some(thread.view().owning_prc)
    &&& pre.prc_mp.dom().contains(thread.view().owning_prc)
    &&& pre.ctn_mp.dom().contains(thread.view().owning_ctn)
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& thread.locking_thread() is None
    &&& thread.view().syscall_progress.view() is None
    &&& !thread.being_killed()
    &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
    &&& edp_idx_valid(edp_idx)
    &&& thread.view().edp_descriptors.view().spec_index(edp_idx as int) == Some(edp_ptr)
    &&& pre.edp_mp.dom().contains(edp_ptr)
    &&& endpoint.locking_thread() is None
    &&& !endpoint.view().queue.view().contains(thrd_ptr)
    &&& waiting_state.is_endpoint_waiting()
    &&& endpoint.view().queue.view().len() == 0 || (endpoint.view().queue_state is SEND) == waiting_state.is_endpoint_send_waiting()
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            let a = pre.cpu_arr.spec_index(i).value.view().view();
            let b = post.cpu_arr.spec_index(i).value.view().view();
            &&& b.owning_ctn == a.owning_ctn
            &&& b.state == if i == cpu_id { CpuState::Idle } else { a.state }
            &&& b.current_prc == if i == cpu_id { None } else { a.current_prc }
            &&& b.current_thrd == if i == cpu_id { None } else { a.current_thrd }
            &&& b.current_pcid == if i == cpu_id { KERNEL_DEFAULT_PCID } else { a.current_pcid }
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            let a = pre.thrd_mp.spec_index(t).view();
            let b = post.thrd_mp.spec_index(t).view();
            &&& b.state == if t == thrd_ptr { waiting_state } else { a.state }
            &&& b.caller == a.caller
            &&& b.callee == a.callee
            &&& b.owning_ctn == a.owning_ctn
            &&& b.owning_prc == a.owning_prc
            &&& b.last_cpu == a.last_cpu
            &&& b.quota_4k == a.quota_4k
            &&& b.quota_2m == a.quota_2m
            &&& b.quota_1g == a.quota_1g
            &&& b.edp_descriptors.view() == a.edp_descriptors.view()
            &&& b.blocking_edp_ptr == if t == thrd_ptr { Some(edp_ptr) } else { a.blocking_edp_ptr }
            &&& b.ipc_payload == if t == thrd_ptr { payload } else { a.ipc_payload }
            &&& b.pager_edp_idx == a.pager_edp_idx
            &&& b.pending_ret == a.pending_ret
            &&& (t == thrd_ptr ==> b.trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value()))
            &&& (t != thrd_ptr ==> b.trap_frame == a.trap_frame)
            &&& b.uses_fp == a.uses_fp
            &&& (t == thrd_ptr && a.uses_fp ==> b.fp_area.view() == pre.cpu_fp.view().view().spec_index(cpu_id as int))
            &&& (!(t == thrd_ptr && a.uses_fp) ==> b.fp_area == a.fp_area)
            &&& b.syscall_progress.view() == a.syscall_progress.view()
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> {
            let a = pre.edp_mp.spec_index(e);
            let b = post.edp_mp.spec_index(e);
            &&& b.view().queue.view() == if e == edp_ptr { a.view().queue.view().push(thrd_ptr) } else { a.view().queue.view() }
            &&& b.view().queue_state == if e == edp_ptr && a.view().queue.view().len() == 0 {
                match waiting_state { ThreadState::SENDING | ThreadState::CALLING { .. } => EndpointState::SEND, _ => EndpointState::RECEIVE }
            } else { a.view().queue_state }
            &&& b.view().owning_thrds.view() == a.view().owning_thrds.view()
            &&& b.view().owning_ctn == a.view().owning_ctn
            &&& b.being_killed() == a.being_killed()
        }
}

#[verifier::opaque]
/// The live caller running on `cpu_id` hands its CPU to the live head `callee_thrd_ptr` of the endpoint at
/// `edp_idx`, a receive-call waiter of its container: the callee is dequeued, records the caller, and
/// runs on `cpu_id` with its saved frame restored; the caller saves the frame of the trap-frame slot and waits for the reply; the
/// callee's process PCID entry `flushed_pcid` is flushed. The caller's extended registers go to its save area, and the cpu takes
/// the callee's area or its initial content.
pub open spec fn kernel_ipc_call_handoff_fields(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    callee_thrd_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>,
) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let caller = pre.thrd_mp.spec_index(caller_thrd_ptr);
    let callee = pre.thrd_mp.spec_index(callee_thrd_ptr);
    let next_pcid = pre.prc_mp.spec_index(callee.view().owning_prc).view_rodata().view().pcid;
    let endpoint = pre.edp_mp.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& !(pre.cpu_op.view().view().spec_index(cpu_id as int) is User)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_fp.view().view() == if callee.view().uses_fp { pre.cpu_fp.view().view().update(cpu_id as int, callee.view().fp_area.view()) } else if cpu.fp_on {
        pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state())
    } else { pre.cpu_fp.view().view() }
    &&& post.cpu_trap_frame.view().view().dom() == pre.cpu_trap_frame.view().view().dom()
    &&& post.cpu_trap_frame.view().view().remove(cpu_id) == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).value() == callee.view().trap_frame.view()->Some_0
    &&& forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
        pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
        pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
        pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
        }
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
    &&& kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view())
    &&& kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp)
    &&& kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp)
    &&& kernel_container_nonlock_fields_and_quotas_unchanged(pre, post)
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_tlb.view() == match flushed_pcid {
        Some(pcid) => pre.cpu_tlb.view().insert((cpu_id, pcid), post.cpu_tlb.spec_index((cpu_id, pcid))),
        None => pre.cpu_tlb.view(),
    }
    &&& post.cpu_tlb.structure_caches() == match flushed_pcid {
        Some(pcid) => pre.cpu_tlb.structure_caches().insert((cpu_id, pcid), post.cpu_tlb.structure_cache((cpu_id, pcid))),
        None => pre.cpu_tlb.structure_caches(),
    }
    &&& flushed_pcid matches Some(pcid) ==> cpu_tlb_subset_of_cacheable(*post, cpu_id, pcid, post.cpu_tlb.spec_index((cpu_id, pcid)), post.cpu_tlb.structure_cache((cpu_id, pcid)))
    &&& flushed_pcid matches Some(pcid) ==> pcid == pre.prc_mp.spec_index(callee.view().owning_prc).view_rodata().view().pcid && cpu.current_prc != Some(callee.view().owning_prc)
    &&& pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, cpu_id, next_pcid)
    &&& flushed_pcid is None ==> !pre.pcid_needflush.spec_index(cpu_id, next_pcid).view().needflush || cpu.current_pcid == next_pcid
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(caller_thrd_ptr)
    &&& cpu.current_prc == Some(caller.view().owning_prc)
    &&& pre.prc_mp.dom().contains(caller.view().owning_prc)
    &&& pre.ctn_mp.dom().contains(caller.view().owning_ctn)
    &&& pre.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& caller.locking_thread() is None
    &&& caller.view().syscall_progress.view() is None
    &&& !caller.being_killed()
    &&& caller.view().state == (ThreadState::RUNNING { cpu_id })
    &&& caller.view().callee is None
    &&& edp_idx_valid(edp_idx)
    &&& caller.view().edp_descriptors.view().spec_index(edp_idx as int) == Some(edp_ptr)
    &&& pre.edp_mp.dom().contains(edp_ptr)
    &&& endpoint.locking_thread() is None
    &&& !endpoint.view().queue.view().contains(caller_thrd_ptr)
    &&& endpoint.view().queue.view().len() > 0
    &&& endpoint.view().queue.view().spec_index(0) == callee_thrd_ptr
    &&& endpoint.view().queue_state is RECEIVE
    &&& callee_thrd_ptr != caller_thrd_ptr
    &&& pre.thrd_mp.dom().contains(callee_thrd_ptr)
    &&& callee.locking_thread() is None
    &&& !callee.being_killed()
    &&& callee.view().state is RECEIVING_CALL
    &&& callee.view().caller is None
    &&& callee.view().callee is None
    &&& callee.view().blocking_edp_ptr == Some(edp_ptr)
    &&& callee.view().owning_ctn == caller.view().owning_ctn
    &&& pre.prc_mp.dom().contains(callee.view().owning_prc)
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            let a = pre.cpu_arr.spec_index(i).value.view().view();
            let b = post.cpu_arr.spec_index(i).value.view().view();
            &&& b.owning_ctn == a.owning_ctn
            &&& b.state == a.state
            &&& b.current_prc == if i == cpu_id { Some(callee.view().owning_prc) } else { a.current_prc }
            &&& b.current_thrd == if i == cpu_id { Some(callee_thrd_ptr) } else { a.current_thrd }
            &&& b.current_pcid == if i == cpu_id { next_pcid } else { a.current_pcid }
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            let a = pre.thrd_mp.spec_index(t).view();
            let b = post.thrd_mp.spec_index(t).view();
            &&& b.state == if t == callee_thrd_ptr { ThreadState::RUNNING { cpu_id } } else if t == caller_thrd_ptr { ThreadState::WAITING_REPLY { in_interrupt } } else { a.state }
            &&& b.caller == if t == callee_thrd_ptr { Some(caller_thrd_ptr) } else { a.caller }
            &&& b.callee == if t == caller_thrd_ptr { Some(callee_thrd_ptr) } else { a.callee }
            &&& b.owning_ctn == a.owning_ctn
            &&& b.owning_prc == a.owning_prc
            &&& b.last_cpu == if t == callee_thrd_ptr { cpu_id } else { a.last_cpu }
            &&& b.quota_4k == a.quota_4k
            &&& b.quota_2m == a.quota_2m
            &&& b.quota_1g == a.quota_1g
            &&& b.edp_descriptors.view() == a.edp_descriptors.view()
            &&& b.blocking_edp_ptr == if t == callee_thrd_ptr { None } else { a.blocking_edp_ptr }
            &&& b.ipc_payload == a.ipc_payload
            &&& b.pager_edp_idx == a.pager_edp_idx
            &&& b.pending_ret == a.pending_ret
            &&& (t == callee_thrd_ptr ==> b.trap_frame.is_none())
            &&& (t == caller_thrd_ptr ==> b.trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value()))
            &&& (t != callee_thrd_ptr && t != caller_thrd_ptr ==> b.trap_frame == a.trap_frame)
            &&& b.uses_fp == a.uses_fp
            &&& (t == caller_thrd_ptr && a.uses_fp ==> b.fp_area.view() == pre.cpu_fp.view().view().spec_index(cpu_id as int))
            &&& (!(t == caller_thrd_ptr && a.uses_fp) ==> b.fp_area == a.fp_area)
            &&& b.syscall_progress.view() == a.syscall_progress.view()
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> {
            let a = pre.edp_mp.spec_index(e);
            let b = post.edp_mp.spec_index(e);
            &&& b.view().queue.view() == if e == edp_ptr { a.view().queue.view().skip(1) } else { a.view().queue.view() }
            &&& b.view().queue_state == a.view().queue_state
            &&& b.view().owning_thrds.view() == a.view().owning_thrds.view()
            &&& b.view().owning_ctn == a.view().owning_ctn
            &&& b.being_killed() == a.being_killed()
        }
}

#[verifier::opaque]
/// The live receive-call thread running on `cpu_id` accepts the live calling head `caller_thrd_ptr` of the endpoint
/// at `edp_idx`, a caller of its container: the caller is dequeued and waits for the reply with the
/// callee recorded, and the callee records the caller and keeps running.
pub open spec fn kernel_ipc_accept_call_fields(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_thrd_ptr: RwLockThreadPtr,
) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let callee = pre.thrd_mp.spec_index(callee_thrd_ptr);
    let caller = pre.thrd_mp.spec_index(caller_thrd_ptr);
    let endpoint = pre.edp_mp.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, edp_mp: post.edp_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
    &&& forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
        pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
        pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread()
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            let a = pre.cpu_arr.spec_index(i).value.view().view();
            let b = post.cpu_arr.spec_index(i).value.view().view();
            &&& b.owning_ctn == a.owning_ctn
            &&& b.state == a.state
            &&& b.current_prc == a.current_prc
            &&& b.current_thrd == a.current_thrd
            &&& b.current_pcid == a.current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(callee_thrd_ptr)
    &&& cpu.current_prc == Some(callee.view().owning_prc)
    &&& pre.prc_mp.dom().contains(callee.view().owning_prc)
    &&& pre.ctn_mp.dom().contains(callee.view().owning_ctn)
    &&& pre.thrd_mp.dom().contains(callee_thrd_ptr)
    &&& callee.locking_thread() is None
    &&& callee.view().syscall_progress.view() is None
    &&& !callee.being_killed()
    &&& callee.view().state == (ThreadState::RUNNING { cpu_id })
    &&& callee.view().caller is None
    &&& callee.view().callee is None
    &&& edp_idx_valid(edp_idx)
    &&& callee.view().edp_descriptors.view().spec_index(edp_idx as int) == Some(edp_ptr)
    &&& pre.edp_mp.dom().contains(edp_ptr)
    &&& endpoint.locking_thread() is None
    &&& !endpoint.view().queue.view().contains(callee_thrd_ptr)
    &&& endpoint.view().queue.view().len() > 0
    &&& endpoint.view().queue.view().spec_index(0) == caller_thrd_ptr
    &&& endpoint.view().queue_state is SEND
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& pre.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& caller.locking_thread() is None
    &&& !caller.being_killed()
    &&& caller.view().state is CALLING
    &&& caller.view().callee is None
    &&& caller.view().blocking_edp_ptr == Some(edp_ptr)
    &&& caller.view().owning_ctn == callee.view().owning_ctn
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            let a = pre.thrd_mp.spec_index(t).view();
            let b = post.thrd_mp.spec_index(t).view();
            &&& b.state == if t == caller_thrd_ptr { ThreadState::WAITING_REPLY { in_interrupt: caller.view().state->CALLING_in_interrupt } } else { a.state }
            &&& b.caller == if t == callee_thrd_ptr { Some(caller_thrd_ptr) } else { a.caller }
            &&& b.callee == if t == caller_thrd_ptr { Some(callee_thrd_ptr) } else { a.callee }
            &&& b.owning_ctn == a.owning_ctn
            &&& b.owning_prc == a.owning_prc
            &&& b.last_cpu == a.last_cpu
            &&& b.quota_4k == a.quota_4k
            &&& b.quota_2m == a.quota_2m
            &&& b.quota_1g == a.quota_1g
            &&& b.edp_descriptors.view() == a.edp_descriptors.view()
            &&& b.blocking_edp_ptr == if t == caller_thrd_ptr { None } else { a.blocking_edp_ptr }
            &&& b.ipc_payload == a.ipc_payload
            &&& b.pager_edp_idx == a.pager_edp_idx
            &&& b.pending_ret == a.pending_ret
            &&& b.trap_frame == a.trap_frame
            &&& b.uses_fp == a.uses_fp
            &&& b.fp_area == a.fp_area
            &&& b.syscall_progress.view() == a.syscall_progress.view()
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> {
            let a = pre.edp_mp.spec_index(e);
            let b = post.edp_mp.spec_index(e);
            &&& b.view().queue.view() == if e == edp_ptr { a.view().queue.view().skip(1) } else { a.view().queue.view() }
            &&& b.view().queue_state == a.view().queue_state
            &&& b.view().owning_thrds.view() == a.view().owning_thrds.view()
            &&& b.view().owning_ctn == a.view().owning_ctn
            &&& b.being_killed() == a.being_killed()
        }
}

#[verifier::opaque]
/// The live callee running on `cpu_id` replies to its recorded live caller `caller_thrd_ptr` and hands it the CPU:
/// the caller resumes with its saved frame on `cpu_id`, the callee saves the frame of the trap-frame slot, drops the caller, and waits
/// for the next call on the endpoint at `edp_idx`; the caller's process PCID entry `flushed_pcid` is
/// flushed. The callee's extended registers go to its save area, and the cpu takes the caller's area or its initial content.
pub open spec fn kernel_ipc_reply_handoff_fields(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, callee_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_thrd_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>,
) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let callee = pre.thrd_mp.spec_index(callee_thrd_ptr);
    let caller = pre.thrd_mp.spec_index(caller_thrd_ptr);
    let next_pcid = pre.prc_mp.spec_index(caller.view().owning_prc).view_rodata().view().pcid;
    let endpoint = pre.edp_mp.spec_index(edp_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& !(pre.cpu_op.view().view().spec_index(cpu_id as int) is User)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_fp.view().view() == if caller.view().uses_fp { pre.cpu_fp.view().view().update(cpu_id as int, caller.view().fp_area.view()) } else if cpu.fp_on {
        pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state())
    } else { pre.cpu_fp.view().view() }
    &&& post.cpu_trap_frame.view().view().dom() == pre.cpu_trap_frame.view().view().dom()
    &&& post.cpu_trap_frame.view().view().remove(cpu_id) == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.cpu_trap_frame.view().view().spec_index(cpu_id).value() == caller.view().trap_frame.view()->Some_0
    &&& forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
        pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
        pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
        pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
        }
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
    &&& kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view())
    &&& kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp)
    &&& kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp)
    &&& kernel_container_nonlock_fields_and_quotas_unchanged(pre, post)
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_tlb.view() == match flushed_pcid {
        Some(pcid) => pre.cpu_tlb.view().insert((cpu_id, pcid), post.cpu_tlb.spec_index((cpu_id, pcid))),
        None => pre.cpu_tlb.view(),
    }
    &&& post.cpu_tlb.structure_caches() == match flushed_pcid {
        Some(pcid) => pre.cpu_tlb.structure_caches().insert((cpu_id, pcid), post.cpu_tlb.structure_cache((cpu_id, pcid))),
        None => pre.cpu_tlb.structure_caches(),
    }
    &&& flushed_pcid matches Some(pcid) ==> cpu_tlb_subset_of_cacheable(*post, cpu_id, pcid, post.cpu_tlb.spec_index((cpu_id, pcid)), post.cpu_tlb.structure_cache((cpu_id, pcid)))
    &&& flushed_pcid matches Some(pcid) ==> pcid == pre.prc_mp.spec_index(caller.view().owning_prc).view_rodata().view().pcid && cpu.current_prc != Some(caller.view().owning_prc)
    &&& pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, cpu_id, next_pcid)
    &&& flushed_pcid is None ==> !pre.pcid_needflush.spec_index(cpu_id, next_pcid).view().needflush || cpu.current_pcid == next_pcid
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(callee_thrd_ptr)
    &&& cpu.current_prc == Some(callee.view().owning_prc)
    &&& pre.prc_mp.dom().contains(callee.view().owning_prc)
    &&& pre.ctn_mp.dom().contains(callee.view().owning_ctn)
    &&& pre.thrd_mp.dom().contains(callee_thrd_ptr)
    &&& callee.locking_thread() is None
    &&& callee.view().syscall_progress.view() is None
    &&& !callee.being_killed()
    &&& callee.view().state == (ThreadState::RUNNING { cpu_id })
    &&& callee.view().caller == Some(caller_thrd_ptr)
    &&& callee.view().callee is None
    &&& edp_idx_valid(edp_idx)
    &&& callee.view().edp_descriptors.view().spec_index(edp_idx as int) == Some(edp_ptr)
    &&& pre.edp_mp.dom().contains(edp_ptr)
    &&& endpoint.locking_thread() is None
    &&& !endpoint.view().queue.view().contains(callee_thrd_ptr)
    &&& endpoint.view().queue.view().len() == 0 || endpoint.view().queue_state is RECEIVE
    &&& caller_thrd_ptr != callee_thrd_ptr
    &&& pre.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& caller.locking_thread() is None
    &&& !caller.being_killed()
    &&& caller.view().state is WAITING_REPLY
    &&& caller.view().callee == Some(callee_thrd_ptr)
    &&& caller.view().owning_ctn == callee.view().owning_ctn
    &&& pre.prc_mp.dom().contains(caller.view().owning_prc)
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            let a = pre.cpu_arr.spec_index(i).value.view().view();
            let b = post.cpu_arr.spec_index(i).value.view().view();
            &&& b.owning_ctn == a.owning_ctn
            &&& b.state == a.state
            &&& b.current_prc == if i == cpu_id { Some(caller.view().owning_prc) } else { a.current_prc }
            &&& b.current_thrd == if i == cpu_id { Some(caller_thrd_ptr) } else { a.current_thrd }
            &&& b.current_pcid == if i == cpu_id { next_pcid } else { a.current_pcid }
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            let a = pre.thrd_mp.spec_index(t).view();
            let b = post.thrd_mp.spec_index(t).view();
            &&& b.state == if t == caller_thrd_ptr { ThreadState::RUNNING { cpu_id } } else if t == callee_thrd_ptr { ThreadState::RECEIVING_CALL } else { a.state }
            &&& b.caller == if t == callee_thrd_ptr { None } else { a.caller }
            &&& b.callee == if t == caller_thrd_ptr { None } else { a.callee }
            &&& b.owning_ctn == a.owning_ctn
            &&& b.owning_prc == a.owning_prc
            &&& b.last_cpu == if t == caller_thrd_ptr { cpu_id } else { a.last_cpu }
            &&& b.quota_4k == a.quota_4k
            &&& b.quota_2m == a.quota_2m
            &&& b.quota_1g == a.quota_1g
            &&& b.edp_descriptors.view() == a.edp_descriptors.view()
            &&& b.blocking_edp_ptr == if t == callee_thrd_ptr { Some(edp_ptr) } else { a.blocking_edp_ptr }
            &&& b.ipc_payload == if t == callee_thrd_ptr { IpcPayload::Empty } else { a.ipc_payload }
            &&& b.pager_edp_idx == a.pager_edp_idx
            &&& b.pending_ret == a.pending_ret
            &&& (t == caller_thrd_ptr ==> b.trap_frame.is_none())
            &&& (t == callee_thrd_ptr ==> b.trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value()))
            &&& (t != caller_thrd_ptr && t != callee_thrd_ptr ==> b.trap_frame == a.trap_frame)
            &&& b.uses_fp == a.uses_fp
            &&& (t == callee_thrd_ptr && a.uses_fp ==> b.fp_area.view() == pre.cpu_fp.view().view().spec_index(cpu_id as int))
            &&& (!(t == callee_thrd_ptr && a.uses_fp) ==> b.fp_area == a.fp_area)
            &&& b.syscall_progress.view() == a.syscall_progress.view()
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> {
            let a = pre.edp_mp.spec_index(e);
            let b = post.edp_mp.spec_index(e);
            &&& b.view().queue.view() == if e == edp_ptr { a.view().queue.view().push(callee_thrd_ptr) } else { a.view().queue.view() }
            &&& b.view().queue_state == if e == edp_ptr && a.view().queue.view().len() == 0 { EndpointState::RECEIVE } else { a.view().queue_state }
            &&& b.view().owning_thrds.view() == a.view().owning_thrds.view()
            &&& b.view().owning_ctn == a.view().owning_ctn
            &&& b.being_killed() == a.being_killed()
        }
}

#[verifier::opaque]
/// The live head `peer_thrd_ptr` of the endpoint at `edp_idx`, waiting opposite to the live caller
/// running on `cpu_id`, is dequeued and scheduled with `peer_result`; with `cpu_transfer == Some((cpu, receiver))`
/// that Off CPU also moves to the receiver's container, and with `pci_transfer == Some((bdf, sender, receiver))`
/// that PCI function moves, detached and without BAR mappings, from the sender's to the receiver's ownership and page-table
/// PCI function array, while every other function stays attached exactly when it was; both page tables, and the sender's
/// IOMMU table when the function is attached, are unlocked at the start. Detaching an attached function empties
/// the sender table's old DID domain; detaching the B/D/F of that DID moves the table's DID as `pci_handoff_new_table_did_valid` states.
/// Only that table's DID changes; every IOMMU table keeps its present mappings.
pub open spec fn kernel_ipc_rendezvous_fields(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>,
) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let caller = pre.thrd_mp.spec_index(caller_thrd_ptr);
    let peer = pre.thrd_mp.spec_index(peer_thrd_ptr);
    let endpoint = pre.edp_mp.spec_index(edp_ptr);
    let peer_ctn_ptr = peer.view().owning_ctn;
    let wake_cpu_id = if peer_ctn_ptr == caller.view().owning_ctn { cpu_id } else { peer.view().last_cpu };
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_thrd == Some(caller_thrd_ptr)
    &&& cpu.current_prc == Some(caller.view().owning_prc)
    &&& pre.prc_mp.dom().contains(caller.view().owning_prc)
    &&& pre.thrd_mp.dom().contains(caller_thrd_ptr)
    &&& caller.locking_thread() is None
    &&& caller.view().syscall_progress.view() is None
    &&& !caller.being_killed()
    &&& caller.view().state == (ThreadState::RUNNING { cpu_id })
    &&& edp_idx_valid(edp_idx)
    &&& caller.view().edp_descriptors.view().spec_index(edp_idx as int) == Some(edp_ptr)
    &&& pre.edp_mp.dom().contains(edp_ptr)
    &&& endpoint.locking_thread() is None
    &&& !endpoint.view().queue.view().contains(caller_thrd_ptr)
    &&& waiting_state.is_endpoint_waiting()
    &&& endpoint.view().queue.view().len() > 0
    &&& endpoint.view().queue.view().spec_index(0) == peer_thrd_ptr
    &&& (endpoint.view().queue_state is SEND) != waiting_state.is_endpoint_send_waiting()
    &&& pre.thrd_mp.dom().contains(peer_thrd_ptr)
    &&& peer_thrd_ptr != caller_thrd_ptr
    &&& peer.locking_thread() is None
    &&& !peer.being_killed()
    &&& peer.view().state.is_endpoint_waiting()
    &&& peer.view().blocking_edp_ptr == Some(edp_ptr)
    &&& pre.ctn_mp.dom().contains(peer_ctn_ptr)
    &&& pre.ctn_mp.dom().contains(caller.view().owning_ctn)
    &&& (cpu_transfer is Some ==> index_valid(NUM_CPUS, cpu_transfer->Some_0.0) && pre.thrd_mp.dom().contains(cpu_transfer->Some_0.1))
    &&& cpu_transfer is Some ==> pre.cpu_arr.spec_index(cpu_transfer->Some_0.0).value.locking_thread() is None
    &&& pci_transfer is None ==> {
        &&& kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view())
        &&& kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp)
        &&& kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp)
        &&& post.irt.view().owners() == pre.irt.view().owners()
        &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
        &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    }
    &&& pci_transfer matches Some((bdf, sender, receiver)) ==> {
        let sender_table = pre.prc_mp.spec_index(sender).view().it_ptr;
        let attached = iommu_roots2attached(pre.irt.view().iommu_roots());
        let old_did = match sender_table { Some(t) => pre.it_mp.spec_index(t).view().did, None => None };
        let sender_pt = pre.prc_mp.spec_index(sender).view().pt_ptr;
        let receiver_pt = pre.prc_mp.spec_index(receiver).view().pt_ptr;
        &&& pci_bdf_valid(bdf.0, bdf.1, bdf.2)
        &&& pre.prc_mp.dom().contains(sender)
        &&& pre.prc_mp.dom().contains(receiver)
        &&& sender != receiver
        &&& !pre.prc_mp.spec_index(sender).view().zombie
        &&& !pre.prc_mp.spec_index(receiver).view().zombie
        &&& pre.pt_mp.dom().contains(sender_pt)
        &&& pre.pt_mp.dom().contains(receiver_pt)
        &&& sender_pt != receiver_pt
        &&& pre.pt_mp.spec_index(sender_pt).locking_thread() is None
        &&& pre.pt_mp.spec_index(receiver_pt).locking_thread() is None
        &&& post.pt_mp.dom() == pre.pt_mp.dom()
        &&& forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
            pre.pt_mp.dom().contains(p) ==> {
                let before = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p);
                let after = whole_pagetable(post.pt_mp, post.pt_lower.view(), p);
                let counts = before.higher.pci.mapping_counts();
                &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
                &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
                &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
                &&& after.higher.pci.mapping_counts() == if p == sender_pt { counts.remove(bdf) } else if p == receiver_pt { counts.insert(bdf, 0) } else { counts }
            }
        &&& sender_table matches Some(t) ==> attached.spec_index(bdf.0 as int).spec_index(bdf.1 as int).spec_index(bdf.2 as int) ==> pre.it_mp.dom().contains(t) && pre.it_mp.spec_index(t).locking_thread() is None
        &&& post.irt.view().owners() == per_bdf_update(pre.irt.view().owners(), bdf.0 as int, bdf.1 as int, bdf.2 as int, Some(receiver))
        &&& forall|b: usize, d: usize, f: usize| #![trigger post.irt.view().spec_index_iommu_root(b, d, f)] pci_bdf_valid(b, d, f)
            ==> (post.irt.view().spec_index_iommu_root(b, d, f) is Some) == ((b, d, f) != bdf && pre.irt.view().spec_index_iommu_root(b, d, f) is Some)
        &&& post.iommu_tlb.view() == if attached.spec_index(bdf.0 as int).spec_index(bdf.1 as int).spec_index(bdf.2 as int) && old_did is Some {
            pre.iommu_tlb.view().insert(old_did->Some_0, post.iommu_tlb.spec_index(old_did->Some_0))
        } else { pre.iommu_tlb.view() }
        &&& attached.spec_index(bdf.0 as int).spec_index(bdf.1 as int).spec_index(bdf.2 as int) && old_did is Some ==> iommu_tlb_subset_of_cacheable(*post, old_did->Some_0, post.iommu_tlb.spec_index(old_did->Some_0))
        &&& sender_table matches Some(t) ==> pci_handoff_new_table_did_valid(pre.irt.view().owners(), attached, sender, bdf, old_did, post.it_mp.spec_index(t).view().did)
        &&& post.it_mp.dom() == pre.it_mp.dom()
        &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> {
                let before = pre.it_mp.spec_index(p).view();
                let after = post.it_mp.spec_index(p).view();
                &&& sender_table != Some(p) ==> after.did == before.did
                &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
            }
        &&& post.prc_mp.dom() == pre.prc_mp.dom()
        &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> {
                let a = pre.prc_mp.spec_index(p);
                let b = post.prc_mp.spec_index(p);
                &&& b.view().zombie == a.view().zombie
                &&& b.view().pt_ptr == a.view().pt_ptr
                &&& b.view().it_ptr == a.view().it_ptr
                &&& b.view().quota_4k == a.view().quota_4k
                &&& b.view().quota_2m == a.view().quota_2m
                &&& b.view().quota_1g == a.view().quota_1g
                &&& b.view().children.view() == a.view().children.view()
                &&& b.view_rodata().view().parent == a.view_rodata().view().parent
                &&& b.view_rodata().view().depth == a.view_rodata().view().depth
                &&& b.view_rodata().view().pcid == a.view_rodata().view().pcid
                &&& b.view_rodata().view().owning_ctn == a.view_rodata().view().owning_ctn
                &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
                &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
                &&& b.being_killed() == a.being_killed()
                &&& b.view().owned_thrds.view() == a.view().owned_thrds.view()
            }
    }
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view()
    &&& forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p)
        ==> post.pcid_needflush.spec_index(c, p).view().needflush == pre.pcid_needflush.spec_index(c, p).view().needflush
    &&& post.cpu_tlb.structure_caches() == pre.cpu_tlb.structure_caches()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& forall|c: RwLockContainerPtr| #![trigger post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))]
        pre.ctn_mp.dom().contains(c) ==> cpu_offline_requests_of(post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))) == cpu_offline_requests_of(pre.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c)))
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            let a = pre.cpu_arr.spec_index(i).value.view().view();
            let b = post.cpu_arr.spec_index(i).value.view().view();
            &&& b.owning_ctn == if cpu_transfer is Some && i == cpu_transfer->Some_0.0 {
                pre.thrd_mp.spec_index(cpu_transfer->Some_0.1).view().owning_ctn
            } else { a.owning_ctn }
            &&& b.state == a.state
            &&& b.current_prc == a.current_prc
            &&& b.current_thrd == a.current_thrd
            &&& b.current_pcid == a.current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
        pre.ctn_mp.dom().contains(c) ==> {
            let queue = scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().sched_ptr));
            scheduler_shards_of(post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)) == if c == peer_ctn_ptr { queue.update(wake_cpu_id as int, queue.spec_index(wake_cpu_id as int).push(peer_thrd_ptr)) } else { queue }
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            let a = pre.thrd_mp.spec_index(t).view();
            let b = post.thrd_mp.spec_index(t).view();
            &&& b.state == if t == peer_thrd_ptr { ThreadState::SCHEDULED { cpu_id: wake_cpu_id } } else { a.state }
            &&& b.caller == a.caller
            &&& b.callee == a.callee
            &&& b.owning_ctn == a.owning_ctn
            &&& b.owning_prc == a.owning_prc
            &&& b.last_cpu == a.last_cpu
            &&& b.quota_4k == a.quota_4k
            &&& b.quota_2m == a.quota_2m
            &&& b.quota_1g == a.quota_1g
            &&& b.edp_descriptors.view() == a.edp_descriptors.view()
            &&& b.blocking_edp_ptr == if t == peer_thrd_ptr { None } else { a.blocking_edp_ptr }
            &&& b.ipc_payload == if t == peer_thrd_ptr { IpcPayload::Empty } else { a.ipc_payload }
            &&& b.pager_edp_idx == a.pager_edp_idx
            &&& b.pending_ret == if t == peer_thrd_ptr { Some(peer_result) } else { a.pending_ret }
            &&& b.trap_frame == a.trap_frame
            &&& b.uses_fp == a.uses_fp
            &&& b.fp_area == a.fp_area
            &&& b.syscall_progress.view() == a.syscall_progress.view()
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> {
            let a = pre.edp_mp.spec_index(e);
            let b = post.edp_mp.spec_index(e);
            &&& b.view().queue.view() == if e == edp_ptr { a.view().queue.view().skip(1) } else { a.view().queue.view() }
            &&& b.view().queue_state == a.view().queue_state
            &&& b.view().owning_thrds.view() == a.view().owning_thrds.view()
            &&& b.view().owning_ctn == a.view().owning_ctn
            &&& b.being_killed() == a.being_killed()
        }
}
} // verus!
