use vstd::prelude::*;
use crate::*;

verus! {
/// A PCID-allocator lock or unlock keeps every allocator's reservations.
proof fn pcid_allocator_lock_op_eof_reservations_kept(pre: KernelK, post: KernelK, allc_ptr: RwLockPcidAllocatorPtr)
    requires
        post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, allc_ptr),
        post.pcid_allc_mp.spec_index(allc_ptr).view_ghost() == pre.pcid_allc_mp.spec_index(allc_ptr).view_ghost(),
    ensures
        forall|pa: RwLockPcidAllocatorPtr, p: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p)]
            pre.pcid_allc_mp.dom().contains(pa)
                ==> post.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p) == pre.pcid_allc_mp.spec_index(pa).view_ghost().reserved.dom().contains(p),
{
}

/// Closes `inv()` after a PCID-allocator write lock or unlock: only the target entry's lock state moved.
pub(super) proof fn pcid_allocator_lock_op_eof(pre: KernelK, post: KernelK, allc_ptr: RwLockPcidAllocatorPtr)
    requires
        pre.inv(),
        pre.pcid_allc_mp.dom().contains(allc_ptr),
        post == (KernelK { pcid_allc_mp: post.pcid_allc_mp, ..pre }),
        post.pcid_allc_mp.perms_wf(),
        post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, allc_ptr),
        post.pcid_allc_mp.spec_index(allc_ptr).inv(),
        post.pcid_allc_mp.spec_index(allc_ptr).view() == pre.pcid_allc_mp.spec_index(allc_ptr).view(),
        post.pcid_allc_mp.spec_index(allc_ptr).view_rodata() == pre.pcid_allc_mp.spec_index(allc_ptr).view_rodata(),
        post.pcid_allc_mp.spec_index(allc_ptr).view_ghost() == pre.pcid_allc_mp.spec_index(allc_ptr).view_ghost(),
        post.pcid_allc_mp.spec_index(allc_ptr).being_killed() == pre.pcid_allc_mp.spec_index(allc_ptr).being_killed(),
        forall|pa: RwLockPcidAllocatorPtr, pcid: Pcid| #![trigger post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid)]
            post.pcid_allc_mp.dom().contains(pa) ==> post.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid) == pre.pcid_allc_mp.spec_index(pa).view().free_stack.view().contains(pcid),
    ensures
        post.inv(),
{
    assert(pcid_allocator_objects_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_objects_wf); };
    assert(pcid_allocator_reservations_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_reservations_wf); };
    assert(post.memory_management_inv()) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
    assert(pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_free_stack_wf); reveal(pcid_allocator_pcid_counters_wf); };
    assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by {
        pcid_allocator_lock_op_eof_reservations_kept(pre, post, allc_ptr); reveal(thread_pcid_counter_reservation_wf);
    };
    assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
}

/// Closes `inv()` after `wlock_pcid_needflush`: the entry is write-held and names its holder cpu; every view is unchanged.
pub(super) proof fn wlock_pcid_needflush_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid, holder: CpuId)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        index_valid(NUM_CPUS, holder),
        post == (KernelK { pcid_needflush: post.pcid_needflush, ..pre }),
        post.pcid_needflush.inv(),
        post.pcid_needflush.spec_index(cpu_id, pcid).inv(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view().index() == (cpu_id, pcid),
        !pre.pcid_needflush.spec_index(cpu_id, pcid).locked(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == Some(holder),
        post.pcid_needflush.spec_index(cpu_id, pcid).locking_thread() is Write,
        post.pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_thrd_id == holder,
        forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)] #![trigger pre.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) ==> {
            &&& post.pcid_needflush.spec_index(c, p).view() == pre.pcid_needflush.spec_index(c, p).view()
            &&& ((c != cpu_id || p != pcid) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p))
        },
    ensures
        post.inv(),
        post.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
{
    assert(post.subsystems_inv()) by { reveal(pcid_needflush_wf); reveal(cpu_hw_cr3_pcid_wf); };
    assert(post.inv()) by { reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_process_pcid_match); reveal(cpu_tlb_wf); reveal(cpu_structure_cache_wf); };
    assert(post.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id) by { reveal(cpu_hw_cr3_pcid_wf); };
}

/// Closes `inv()` after `wunlock_pcid_needflush`: the released entry names no holder, and a released active PCID is
/// stored in the hardware cr3/pcid word with the cpu's current CR3.
pub(super) proof fn wunlock_pcid_needflush_eof(pre: KernelK, post: KernelK, cpu_id: CpuId, pcid: Pcid)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid || pre.cpu_hw_cr3_pcid[cpu_id as int].view() == (pre.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, pcid),
        post == (KernelK { pcid_needflush: post.pcid_needflush, ..pre }),
        post.pcid_needflush.inv(),
        post.pcid_needflush.spec_index(cpu_id, pcid).inv(),
        !post.pcid_needflush.spec_index(cpu_id, pcid).locked(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view_ghost() is None,
        forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)] #![trigger pre.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p) ==> {
            &&& post.pcid_needflush.spec_index(c, p).view() == pre.pcid_needflush.spec_index(c, p).view()
            &&& ((c != cpu_id || p != pcid) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p))
        },
    ensures
        post.inv(),
{
    assert(post.subsystems_inv()) by { reveal(pcid_needflush_wf); reveal(cpu_hw_cr3_pcid_wf); };
    assert(post.inv()) by { reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_process_pcid_match); reveal(cpu_tlb_wf); reveal(cpu_structure_cache_wf); };
}

/// Closes `inv()` after `mark_pcid_needflush`: the write-held entry's flush flag is set; its lock state and holder are
/// unchanged.
pub(super) proof fn mark_pcid_needflush_eof(pre: KernelK, post: KernelK, lctx: LocalContext, cpu_id: CpuId, pcid: Pcid)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        typed_lock_maps_aligned(&pre, &lctx),
        typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
        post == (KernelK { pcid_needflush: post.pcid_needflush, ..pre }),
        post.pcid_needflush.inv(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view() == (PcidNeedFlush { needflush: true, ..pre.pcid_needflush.spec_index(cpu_id, pcid).view() }),
        post.pcid_needflush.spec_index(cpu_id, pcid).locking_thread() == pre.pcid_needflush.spec_index(cpu_id, pcid).locking_thread(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view_ghost() == pre.pcid_needflush.spec_index(cpu_id, pcid).view_ghost(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view_rodata() == pre.pcid_needflush.spec_index(cpu_id, pcid).view_rodata(),
        post.pcid_needflush.spec_index(cpu_id, pcid).view().index() == pre.pcid_needflush.spec_index(cpu_id, pcid).view().index(),
        post.pcid_needflush.spec_index(cpu_id, pcid).is_init(),
        post.pcid_needflush.spec_index(cpu_id, pcid).being_killed() == pre.pcid_needflush.spec_index(cpu_id, pcid).being_killed(),
        post.pcid_needflush.entries_unchanged_except(&pre.pcid_needflush, cpu_id, pcid),
    ensures
        post.inv(),
{
    assert(post.subsystems_inv()) by { reveal(pcid_needflush_wf); reveal(cpu_hw_cr3_pcid_wf); };
    assert(post.inv()) by { reveal(cpu_dirty_map_process_in_cpu_container); reveal(cpu_dirty_map_process_pcid_match); reveal(cpu_tlb_wf); reveal(cpu_structure_cache_wf); };
}
} // verus!
