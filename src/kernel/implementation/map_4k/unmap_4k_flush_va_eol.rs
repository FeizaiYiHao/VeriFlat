use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::unmap_4k_spec::*;
#[cfg(verus_keep_ghost)]
use super::unmap_caller_4k_spec::*;

verus! {
/// Loop state of `flush_pagetable_tlbs_va_range` (`flush_caller_pagetable_tlbs_va_range` when `caller`) after its first
/// `flushed` cpus: the trace grew by at most one step per cpu, each read-locking the cpu set of container `ctn_ptr` and flushing on at most one cpu the `len` pages from `start_va`,
/// 4K or 2M apart by `stride_2m`, under the PCID of the process (of the recorded caller's process when `caller`) while the thread `thrd_ptr`, its process `pre` names, and the
/// process and container locks `held` keeps stay as in `pre`; the containers, IOMMU tables, pages, and cpus `held` holds,
/// and the lock and kill state of cpu `local_cpu`, are unchanged; table `pagetable` keeps its higher half, kill mark, and
/// the reader entry of `held`'s cpu; every window of it that `held` holds keeps its lock state, L1 table, L2 entry, and 2M
/// and 4K mappings.
#[verifier::opaque]
pub(super) open spec fn flush_pagetable_tlbs_va_range_eol_loop_framing(pre: KernelK, cur: KernelK, held: &LocalContext, pre_steps: &KernelSteps, cur_steps: &KernelSteps, snaps: Seq<KernelK>,
    flushed: nat, pagetable: RwLockPageTableRoot, start_va: VAddr, len: usize, stride_2m: bool, local_cpu: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, caller: bool) -> bool
{
    let old_table = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
    let new_table = whole_pagetable(cur.pt_mp, cur.pt_lower.view(), pagetable);
    &&& pre_steps.view().len() <= cur_steps.view().len() <= pre_steps.view().len() + flushed
    &&& forall|j: int| #![trigger cur_steps.view()[j]] 0 <= j < pre_steps.view().len() ==> cur_steps.view()[j] == pre_steps.view()[j]
    &&& cur_steps.view().len() == pre_steps.view().len() + snaps.len()
    &&& forall|k: int| #![trigger snaps[k]] 0 <= k < snaps.len() ==> {
        let s = snaps[k];
        let step = cur_steps.view()[pre_steps.view().len() + k];
        &&& step.old_u == kernel_k_to_kernel_u(s)
        &&& if caller { caller_process_tlb_va_flush_step(step.old_u, step.new_u, local_cpu, start_va, len, stride_2m) } else { current_process_tlb_va_flush_step(step.old_u, step.new_u, local_cpu, start_va, len, stride_2m) }
        &&& s.inv()
        &&& held_threads_unchanged(pre.thrd_mp, s.thrd_mp, held)
        &&& held_processes_unchanged(pre.prc_mp, s.prc_mp, held)
        &&& held_containers_unchanged(pre.ctn_mp, s.ctn_mp, held)
        &&& s.ctn_mp.dom().contains(ctn_ptr)
        &&& s.cpu_arr.spec_index(local_cpu).view().locking_thread() == pre.cpu_arr.spec_index(local_cpu).view().locking_thread()
        &&& s.cpu_arr.spec_index(local_cpu).view().view().view().current_thrd == Some(thrd_ptr)
        &&& s.cpu_op.view().view()[local_cpu as int] == pre.cpu_op.view().view()[local_cpu as int]
        &&& pre.cpu_trap_frame.view().view().dom().contains(local_cpu) ==> s.cpu_trap_frame.view().view()[local_cpu] == pre.cpu_trap_frame.view().view()[local_cpu]
        &&& s.cpu_fp.view().view().spec_index(local_cpu as int) == pre.cpu_fp.view().view().spec_index(local_cpu as int)
        &&& s.pt_mp.dom().contains(pagetable)
        &&& s.pt_mp.spec_index(pagetable).view() == pre.pt_mp.spec_index(pagetable).view()
        &&& s.pt_mp.spec_index(pagetable).locked_by_thread(held.thread_id())
    }
    &&& held_containers_unchanged(pre.ctn_mp, cur.ctn_mp, held)
    &&& held_iommu_tables_unchanged(pre.it_mp, cur.it_mp, held)
    &&& held_pages_unchanged(pre.pg_arr, cur.pg_arr, held)
    &&& forall|held_cpu_id: CpuId| #![trigger held.cpu_lock_map().dom().contains(held_cpu_id)]
        held.cpu_lock_map().dom().contains(held_cpu_id) ==> cur.cpu_arr.spec_index(held_cpu_id).view().view() == pre.cpu_arr.spec_index(held_cpu_id).view().view()
    &&& cur.cpu_arr.spec_index(local_cpu).view().locking_thread() == pre.cpu_arr.spec_index(local_cpu).view().locking_thread()
    &&& cur.cpu_arr.spec_index(local_cpu).view().being_killed() == pre.cpu_arr.spec_index(local_cpu).view().being_killed()
    &&& cur.cpu_arr.spec_index(local_cpu).view().killer_info() == pre.cpu_arr.spec_index(local_cpu).view().killer_info()
    &&& cur.pt_mp.spec_index(pagetable).view() == pre.pt_mp.spec_index(pagetable).view()
    &&& cur.pt_mp.spec_index(pagetable).being_killed() == pre.pt_mp.spec_index(pagetable).being_killed()
    &&& typed_lock_map_contains_mode(held.pagetable_lock_map(), pagetable, TypedLockMode::Read) ==> cur.pt_mp.spec_index(pagetable).locking_thread()->Read_reader_mp.spec_index(held.thread_id())
        == pre.pt_mp.spec_index(pagetable).locking_thread()->Read_reader_mp.spec_index(held.thread_id())
    &&& forall|w: WindowVa| #![trigger held.pagetable_window_lock_map().dom().contains((pagetable, w))] held.pagetable_window_lock_map().dom().contains((pagetable, w)) ==> {
        &&& new_table.window_view(w).lock_state == old_table.window_view(w).lock_state
        &&& new_table.window_view(w).l1_table == old_table.window_view(w).l1_table
        &&& new_table.window_view(w).l2_entry == old_table.window_view(w).l2_entry
        &&& new_table.mapping_2m().dom().contains(w.va) == old_table.mapping_2m().dom().contains(w.va)
        &&& old_table.mapping_2m().dom().contains(w.va) ==> new_table.mapping_2m().spec_index(w.va) == old_table.mapping_2m().spec_index(w.va)
    }
    &&& forall|w: WindowVa, v: VAddr|
        #![trigger held.pagetable_window_lock_map().dom().contains((pagetable, w)), whole_pagetable(cur.pt_mp, cur.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)]
        #![trigger held.pagetable_window_lock_map().dom().contains((pagetable, w)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)]
        held.pagetable_window_lock_map().dom().contains((pagetable, w)) && spec_v2l4index(v) == spec_v2l4index(w.va) && spec_v2l3index(v) == spec_v2l3index(w.va) && spec_v2l2index(v) == spec_v2l2index(w.va) ==> {
            &&& new_table.mapping_4k().dom().contains(v) == old_table.mapping_4k().dom().contains(v)
            &&& old_table.mapping_4k().dom().contains(v) ==> new_table.mapping_4k().spec_index(v) == old_table.mapping_4k().spec_index(v)
        }
}

/// Loop state of `flush_pagetable_tlbs_va_range` after cpu `cpu_id`, from the state before it and the effect of
/// `flush_pagetable_tlb_va_range_on_cpu` on that cpu under the typed lock maps of `held`.
pub(super) proof fn flush_pagetable_tlbs_va_range_eol_flush_step(pre: KernelK, mid: KernelK, post: KernelK, held: &LocalContext, mid_lctx: &LocalContext, pre_steps: &KernelSteps,
    mid_steps: &KernelSteps, post_steps: &KernelSteps, snaps: Seq<KernelK>, rec: Seq<KernelK>, cpu_id: usize, pagetable: RwLockPageTableRoot, start_va: VAddr, len: usize, stride_2m: bool, local_cpu: CpuId, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, caller: bool)
    requires
        flush_pagetable_tlbs_va_range_eol_loop_framing(pre, mid, held, pre_steps, mid_steps, snaps, cpu_id as nat, pagetable, start_va, len, stride_2m, local_cpu, thrd_ptr, ctn_ptr, caller),
        typed_lock_maps_unchanged(held, mid_lctx),
        mid_lctx.thread_id() == held.thread_id(),
        mid_steps.view().len() <= post_steps.view().len() <= mid_steps.view().len() + 1,
        forall|j: int| #![trigger post_steps.view()[j]] 0 <= j < mid_steps.view().len() ==> post_steps.view()[j] == mid_steps.view()[j],
        post_steps.view().len() == mid_steps.view().len() + rec.len(),
        forall|k: int| #![trigger rec[k]] 0 <= k < rec.len() ==> {
            let s = rec[k];
            let step = post_steps.view()[mid_steps.view().len() + k];
            &&& step.old_u == kernel_k_to_kernel_u(s)
            &&& if caller { caller_process_tlb_va_flush_step(step.old_u, step.new_u, local_cpu, start_va, len, stride_2m) } else { current_process_tlb_va_flush_step(step.old_u, step.new_u, local_cpu, start_va, len, stride_2m) }
            &&& s.inv()
            &&& held_threads_unchanged(pre.thrd_mp, s.thrd_mp, held)
            &&& held_processes_unchanged(pre.prc_mp, s.prc_mp, held)
            &&& held_containers_unchanged(pre.ctn_mp, s.ctn_mp, held)
            &&& s.ctn_mp.dom().contains(ctn_ptr)
            &&& s.cpu_arr.spec_index(local_cpu).view().locking_thread() == pre.cpu_arr.spec_index(local_cpu).view().locking_thread()
            &&& s.cpu_arr.spec_index(local_cpu).view().view().view().current_thrd == Some(thrd_ptr)
            &&& s.cpu_op.view().view()[local_cpu as int] == pre.cpu_op.view().view()[local_cpu as int]
            &&& pre.cpu_trap_frame.view().view().dom().contains(local_cpu) ==> s.cpu_trap_frame.view().view()[local_cpu] == pre.cpu_trap_frame.view().view()[local_cpu]
            &&& s.cpu_fp.view().view().spec_index(local_cpu as int) == pre.cpu_fp.view().view().spec_index(local_cpu as int)
            &&& s.pt_mp.dom().contains(pagetable)
            &&& s.pt_mp.spec_index(pagetable).view() == pre.pt_mp.spec_index(pagetable).view()
            &&& s.pt_mp.spec_index(pagetable).locked_by_thread(held.thread_id())
        },
        forall|held_cpu_id: CpuId| #![trigger mid_lctx.cpu_lock_map().dom().contains(held_cpu_id)]
            mid_lctx.cpu_lock_map().dom().contains(held_cpu_id) ==> post.cpu_arr.spec_index(held_cpu_id).view().view() == mid.cpu_arr.spec_index(held_cpu_id).view().view(),
        post.cpu_arr.spec_index(local_cpu).view().locking_thread() == mid.cpu_arr.spec_index(local_cpu).view().locking_thread(),
        post.cpu_arr.spec_index(local_cpu).view().being_killed() == mid.cpu_arr.spec_index(local_cpu).view().being_killed(),
        post.cpu_arr.spec_index(local_cpu).view().killer_info() == mid.cpu_arr.spec_index(local_cpu).view().killer_info(),
        held_containers_unchanged(mid.ctn_mp, post.ctn_mp, mid_lctx),
        held_iommu_tables_unchanged(mid.it_mp, post.it_mp, mid_lctx),
        held_pages_unchanged(mid.pg_arr, post.pg_arr, mid_lctx),
        post.pt_mp.spec_index(pagetable).view() == mid.pt_mp.spec_index(pagetable).view(),
        post.pt_mp.spec_index(pagetable).being_killed() == mid.pt_mp.spec_index(pagetable).being_killed(),
        typed_lock_map_contains_mode(mid_lctx.pagetable_lock_map(), pagetable, TypedLockMode::Read) ==> post.pt_mp.spec_index(pagetable).locking_thread()->Read_reader_mp.spec_index(mid_lctx.thread_id())
            == mid.pt_mp.spec_index(pagetable).locking_thread()->Read_reader_mp.spec_index(mid_lctx.thread_id()),
        forall|w: WindowVa| #![trigger mid_lctx.pagetable_window_lock_map().dom().contains((pagetable, w))] mid_lctx.pagetable_window_lock_map().dom().contains((pagetable, w)) ==> {
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).lock_state == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).window_view(w).lock_state
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).l1_table == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).window_view(w).l1_table
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).l2_entry == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).window_view(w).l2_entry
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).stale_cpus is None
                || (cpu_id + 1 < NUM_CPUS && whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).stale_cpus == Some(Set::range((cpu_id + 1) as usize, NUM_CPUS)))
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m().dom().contains(w.va) == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).mapping_2m().dom().contains(w.va)
            &&& whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).mapping_2m().dom().contains(w.va)
                ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m().spec_index(w.va) == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).mapping_2m().spec_index(w.va)
        },
        forall|w: WindowVa, v: VAddr|
            #![trigger mid_lctx.pagetable_window_lock_map().dom().contains((pagetable, w)), whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)]
            #![trigger mid_lctx.pagetable_window_lock_map().dom().contains((pagetable, w)), whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)]
            mid_lctx.pagetable_window_lock_map().dom().contains((pagetable, w)) && spec_v2l4index(v) == spec_v2l4index(w.va) && spec_v2l3index(v) == spec_v2l3index(w.va) && spec_v2l2index(v) == spec_v2l2index(w.va) ==> {
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k().dom().contains(v) == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)
                &&& whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)
                    ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k().spec_index(v) == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).mapping_4k().spec_index(v)
            },
    ensures
        flush_pagetable_tlbs_va_range_eol_loop_framing(pre, post, held, pre_steps, post_steps, snaps + rec, (cpu_id + 1) as nat, pagetable, start_va, len, stride_2m, local_cpu, thrd_ptr, ctn_ptr, caller),
{
    reveal(flush_pagetable_tlbs_va_range_eol_loop_framing);
}

/// Loop state of `flush_pagetable_tlbs_va_range` after cpu `cpu_id`, from the state before it and the effect of
/// `drop_stale_cpu_after_va_flush` on that cpu under the typed lock maps of `held`; the trace is unchanged.
pub(super) proof fn flush_pagetable_tlbs_va_range_eol_drop_step(pre: KernelK, mid: KernelK, post: KernelK, held: &LocalContext, lctx: &LocalContext, pre_steps: &KernelSteps,
    steps: &KernelSteps, snaps: Seq<KernelK>, cpu_id: usize, pagetable: RwLockPageTableRoot, start_va: VAddr, len: usize, stride_2m: bool, local_cpu: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, caller: bool)
    requires
        flush_pagetable_tlbs_va_range_eol_loop_framing(pre, mid, held, pre_steps, steps, snaps, cpu_id as nat, pagetable, start_va, len, stride_2m, local_cpu, thrd_ptr, ctn_ptr, caller),
        typed_lock_maps_unchanged(held, lctx),
        post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..mid }),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).lower == (PageTableLower { window_stale_cpus: whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).lower.window_stale_cpus,
            ..whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).lower }),
        post.pt_mp.spec_index(pagetable).locking_thread() == mid.pt_mp.spec_index(pagetable).locking_thread(),
        post.pt_mp.spec_index(pagetable).being_killed() == mid.pt_mp.spec_index(pagetable).being_killed(),
        post.pt_mp.spec_index(pagetable).view() == mid.pt_mp.spec_index(pagetable).view(),
        forall|w: WindowVa| #![trigger lctx.pagetable_window_lock_map().dom().contains((pagetable, w))] lctx.pagetable_window_lock_map().dom().contains((pagetable, w)) ==> {
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).lock_state == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).window_view(w).lock_state
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).l1_table == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).window_view(w).l1_table
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).l2_entry == whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable).window_view(w).l2_entry
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).stale_cpus is None
                || (cpu_id + 1 < NUM_CPUS && whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).stale_cpus == Some(Set::range((cpu_id + 1) as usize, NUM_CPUS)))
        },
    ensures
        flush_pagetable_tlbs_va_range_eol_loop_framing(pre, post, held, pre_steps, steps, snaps, (cpu_id + 1) as nat, pagetable, start_va, len, stride_2m, local_cpu, thrd_ptr, ctn_ptr, caller),
{
    reveal(flush_pagetable_tlbs_va_range_eol_loop_framing);
}

/// The ensures of `flush_pagetable_tlbs_va_range` on the trace, the held objects, cpu `local_cpu`, and table `pagetable` and the windows
/// of it that `pre_lctx` holds, from its loop state once every cpu is visited, the held processes and threads it keeps, and
/// the release of the cpu-set read hold `cpu_set_entry` that `held` adds to `pre_lctx`, which changes only the cpu-set map.
pub(super) proof fn flush_pagetable_tlbs_va_range_eol_exit(pre: KernelK, cur: KernelK, post: KernelK, pre_lctx: &LocalContext, held: &LocalContext, pre_steps: &KernelSteps,
    steps: &KernelSteps, snaps: Seq<KernelK>, cpu_id: usize, pagetable: RwLockPageTableRoot, start_va: VAddr, len: usize, stride_2m: bool, local_cpu: CpuId, thrd_ptr: RwLockThreadPtr, cpu_set_ptr: RwLockCpuSetPtr,
    cpu_set_entry: TypedHeldLock, caller: bool)
    requires
        flush_pagetable_tlbs_va_range_eol_loop_framing(pre, cur, held, pre_steps, steps, snaps, cpu_id as nat, pagetable, start_va, len, stride_2m, local_cpu, thrd_ptr, pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn, caller),
        cpu_id == NUM_CPUS,
        typed_lock_maps_inserted(pre_lctx, held, KernelObjId::CpuSet(cpu_set_ptr), cpu_set_entry),
        held.thread_id() == pre_lctx.thread_id(),
        held_processes_unchanged(pre.prc_mp, cur.prc_mp, held),
        held_threads_unchanged(pre.thrd_mp, cur.thrd_mp, held),
        forall|w: WindowVa| #![trigger held.pagetable_window_lock_map().dom().contains((pagetable, w))] held.pagetable_window_lock_map().dom().contains((pagetable, w))
            ==> whole_pagetable(cur.pt_mp, cur.pt_lower.view(), pagetable).window_view(w).stale_cpus is None
                || (cpu_id < NUM_CPUS && whole_pagetable(cur.pt_mp, cur.pt_lower.view(), pagetable).window_view(w).stale_cpus == Some(Set::range(cpu_id, NUM_CPUS))),
        post == (KernelK { cpu_set_mp: post.cpu_set_mp, ..cur }),
    ensures
        pre_steps.view().len() <= steps.view().len() <= pre_steps.view().len() + NUM_CPUS,
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < pre_steps.view().len() ==> steps.view()[j] == pre_steps.view()[j],
        steps.view().len() == pre_steps.view().len() + snaps.len(),
        forall|k: int| #![trigger snaps[k]] 0 <= k < snaps.len() ==> {
            let s = snaps[k];
            let step = steps.view()[pre_steps.view().len() + k];
            let ctn_ptr = pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
            &&& step.old_u == kernel_k_to_kernel_u(s)
            &&& if caller { caller_process_tlb_va_flush_step(step.old_u, step.new_u, local_cpu, start_va, len, stride_2m) } else { current_process_tlb_va_flush_step(step.old_u, step.new_u, local_cpu, start_va, len, stride_2m) }
            &&& s.inv()
            &&& held_threads_unchanged(pre.thrd_mp, s.thrd_mp, pre_lctx)
            &&& held_processes_unchanged(pre.prc_mp, s.prc_mp, pre_lctx)
            &&& held_containers_unchanged(pre.ctn_mp, s.ctn_mp, pre_lctx)
            &&& s.ctn_mp.dom().contains(ctn_ptr)
            &&& s.cpu_arr.spec_index(local_cpu).view().locking_thread() == pre.cpu_arr.spec_index(local_cpu).view().locking_thread()
            &&& s.cpu_arr.spec_index(local_cpu).view().view().view().current_thrd == Some(thrd_ptr)
            &&& s.cpu_op.view().view()[local_cpu as int] == pre.cpu_op.view().view()[local_cpu as int]
            &&& pre.cpu_trap_frame.view().view().dom().contains(local_cpu) ==> s.cpu_trap_frame.view().view()[local_cpu] == pre.cpu_trap_frame.view().view()[local_cpu]
            &&& s.cpu_fp.view().view().spec_index(local_cpu as int) == pre.cpu_fp.view().view().spec_index(local_cpu as int)
            &&& s.pt_mp.dom().contains(pagetable)
            &&& s.pt_mp.spec_index(pagetable).view() == pre.pt_mp.spec_index(pagetable).view()
            &&& s.pt_mp.spec_index(pagetable).locked_by_thread(pre_lctx.thread_id())
        },
        forall|held_cpu_id: CpuId| #![trigger pre_lctx.cpu_lock_map().dom().contains(held_cpu_id)]
            pre_lctx.cpu_lock_map().dom().contains(held_cpu_id) ==> post.cpu_arr.spec_index(held_cpu_id).view().view() == pre.cpu_arr.spec_index(held_cpu_id).view().view(),
        held_containers_unchanged(pre.ctn_mp, post.ctn_mp, pre_lctx),
        held_processes_unchanged(pre.prc_mp, post.prc_mp, pre_lctx),
        held_threads_unchanged(pre.thrd_mp, post.thrd_mp, pre_lctx),
        held_iommu_tables_unchanged(pre.it_mp, post.it_mp, pre_lctx),
        held_pages_unchanged(pre.pg_arr, post.pg_arr, pre_lctx),
        post.cpu_arr.spec_index(local_cpu).view().locking_thread() == pre.cpu_arr.spec_index(local_cpu).view().locking_thread(),
        post.cpu_arr.spec_index(local_cpu).view().being_killed() == pre.cpu_arr.spec_index(local_cpu).view().being_killed(),
        post.cpu_arr.spec_index(local_cpu).view().killer_info() == pre.cpu_arr.spec_index(local_cpu).view().killer_info(),
        post.pt_mp.spec_index(pagetable).view() == pre.pt_mp.spec_index(pagetable).view(),
        post.pt_mp.spec_index(pagetable).being_killed() == pre.pt_mp.spec_index(pagetable).being_killed(),
        typed_lock_map_contains_mode(pre_lctx.pagetable_lock_map(), pagetable, TypedLockMode::Read) ==> post.pt_mp.spec_index(pagetable).locking_thread()->Read_reader_mp.spec_index(pre_lctx.thread_id())
            == pre.pt_mp.spec_index(pagetable).locking_thread()->Read_reader_mp.spec_index(pre_lctx.thread_id()),
        forall|w: WindowVa| #![trigger pre_lctx.pagetable_window_lock_map().dom().contains((pagetable, w))] pre_lctx.pagetable_window_lock_map().dom().contains((pagetable, w)) ==> {
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).lock_state == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).window_view(w).lock_state
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).l1_table == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).window_view(w).l1_table
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).l2_entry == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).window_view(w).l2_entry
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).window_view(w).stale_cpus is None
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m().dom().contains(w.va) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().dom().contains(w.va)
            &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().dom().contains(w.va)
                ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m().spec_index(w.va) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().spec_index(w.va)
        },
        forall|w: WindowVa, v: VAddr|
            #![trigger pre_lctx.pagetable_window_lock_map().dom().contains((pagetable, w)), whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)]
            #![trigger pre_lctx.pagetable_window_lock_map().dom().contains((pagetable, w)), whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)]
            pre_lctx.pagetable_window_lock_map().dom().contains((pagetable, w)) && spec_v2l4index(v) == spec_v2l4index(w.va) && spec_v2l3index(v) == spec_v2l3index(w.va) && spec_v2l2index(v) == spec_v2l2index(w.va) ==> {
                &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k().dom().contains(v) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)
                &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(v)
                    ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k().spec_index(v) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().spec_index(v)
            },
{
    reveal(flush_pagetable_tlbs_va_range_eol_loop_framing);
}

/// Every window of `pagetable` that `held` holds keeps, from `pre` to the loop state `cur` of
/// `flush_pagetable_tlbs_va_range`, its hidden or non-present leaves inside the flush of the `len` pages from `start_va`, 4K
/// or 2M apart by `stride_2m`.
pub(super) proof fn flush_pagetable_tlbs_va_range_eol_held_windows_flushed(pre: KernelK, cur: KernelK, held: &LocalContext, pre_steps: &KernelSteps, cur_steps: &KernelSteps,
    snaps: Seq<KernelK>, flushed: nat, pagetable: RwLockPageTableRoot, start_va: VAddr, len: usize, stride_2m: bool, local_cpu: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, caller: bool)
    requires
        flush_pagetable_tlbs_va_range_eol_loop_framing(pre, cur, held, pre_steps, cur_steps, snaps, flushed, pagetable, start_va, len, stride_2m, local_cpu, thrd_ptr, ctn_ptr, caller),
        held_windows_hidden_leaves_va_flushed(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable), held.pagetable_window_lock_map(), pagetable, start_va, len, stride_2m),
    ensures
        held_windows_hidden_leaves_va_flushed(whole_pagetable(cur.pt_mp, cur.pt_lower.view(), pagetable), held.pagetable_window_lock_map(), pagetable, start_va, len, stride_2m),
        held_containers_unchanged(pre.ctn_mp, cur.ctn_mp, held),
        cur.cpu_arr.spec_index(local_cpu).view().locking_thread() == pre.cpu_arr.spec_index(local_cpu).view().locking_thread(),
{
    reveal(flush_pagetable_tlbs_va_range_eol_loop_framing);
}
}
