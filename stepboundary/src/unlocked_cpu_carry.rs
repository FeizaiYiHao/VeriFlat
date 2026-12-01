//! Actual actor-local CPU writes and TLB flush contracts in section carry.
use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// Trap-frame put is the tracked counterpart of take. Both address the actor's own CPU.
pub proof fn actor_trap_frame_put_carries_holdings(
    section_start: KernelK, tracked krnl: &mut KernelK, tracked lctx: &LocalContext, tracked frame: TrapFramePerm,
)
    requires
        !old(krnl).cpu_trap_frame.view().view().dom().contains(lctx.cpu_id()),
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_trap_frame.borrow_mut().put(lctx, frame);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// Writes the owner's CR3/PCID word, with the permission required by the real atomic store.
pub fn actor_cr3_store_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, cr3: PageTableRoot,
    pcid: Pcid, Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_hw_cr3_pcid[cpu_id].store(cpu_id, cr3, pcid, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// Completes a real current-CPU CR3 flush, including the typed CPU borrow and writeback.
pub fn cpu_array_flush_current_tlb_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, cr3: PageTableRoot, pcid: Pcid,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(cpu_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == lctx.thread_id(),
        cpu_lock_perm.lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_tlb.inv(),
        cpu_id == lctx.cpu_id(),
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == cr3,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pagetable matches Some(ptr) ==> old(krnl).pt_mp.dom().contains(ptr) && old(krnl).pt_mp.spec_index(ptr).view().higher.cr3 == cr3,
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ghost pre = *krnl;
    cpu_array_flush_current_tlb(&mut krnl.cpu_arr, &mut krnl.cpu_tlb, cpu_id, cr3, pcid,
        Ghost(pre), Tracked(lctx), Tracked(cpu_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// Runs the actual flush. The remote form changes store buffers without changing CPU operation state.
pub fn flush_remote_pcid_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, pcid: Pcid, Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_tlb.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id != lctx.cpu_id(),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_tlb.flush_remote_pcid(cpu_id, pcid, Ghost(*krnl), Tracked(krnl.cpu_op.borrow_mut()), Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// Runs the actual flush. The remote form changes store buffers without changing CPU operation state.
pub fn flush_local_va_range_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, pcid: Pcid, va: VAddr, count: usize, stride_2m: bool, Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_tlb.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        va_4k_valid(va),
        stride_2m ==> va_2m_valid(va),
        1 <= count < 0x4000,
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_tlb.flush_local_va_range(cpu_id, pcid, va, count, stride_2m, Ghost(*krnl), Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// Runs the actual flush. The remote form changes store buffers without changing CPU operation state.
pub fn flush_remote_va_range_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, pcid: Pcid, va: VAddr, count: usize, stride_2m: bool, Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_tlb.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id != lctx.cpu_id(),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        va_4k_valid(va),
        stride_2m ==> va_2m_valid(va),
        1 <= count < 0x4000,
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_tlb.flush_remote_va_range(cpu_id, pcid, va, count, stride_2m, Ghost(*krnl), Tracked(krnl.cpu_op.borrow_mut()), Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// Runs the actual flush. The remote form changes store buffers without changing CPU operation state.
pub fn flush_all_local_pcids_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_tlb.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_tlb.flush_all_local_pcids(cpu_id, Ghost(*krnl), Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn actor_wlock_own_cpu_enter_step_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_arr.inv(),
        0 <= cpu_id < NUM_CPUS,
        cpu_id == old(lctx).cpu_id(),
        !old(krnl).cpu_arr.spec_index(cpu_id).view().locked() ==> old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id),
        !(old(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata().process_source() is Dynamic),
        wlock_requires(old(krnl).cpu_arr.spec_index(cpu_id).view(), old(lctx)),
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() ==> old(lctx).lock_id_acyclic(old(krnl).cpu_arr.lock_id_by_index(cpu_id)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_arr.wlock_own_cpu_enter_step(cpu_id, Tracked(krnl.cpu_op.borrow_mut()), Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

/// A successfully entered kernel step supplies the own-CPU hold needed to compose two framing transitions.
pub fn successful_own_cpu_lock_implies_step_boundary_framing_transitive(
    krnl: &mut KernelK, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>, Ghost(mid): Ghost<KernelK>, Ghost(post): Ghost<KernelK>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).kernel_view_locking_state() is Acquire,
        !old(lctx).cpu_lock_map().dom().contains(cpu_id),
        old(lctx).no_locks_held(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        ret is Some ==> final(lctx).cpu_lock_map().dom().contains(cpu_id),
        ret is Some && kernel_step_boundary_framing(*final(krnl), mid, *final(lctx)) && kernel_step_boundary_framing(mid, post, *final(lctx))
            ==> kernel_step_boundary_framing(*final(krnl), post, *final(lctx)),
{
    let ret = krnl.wlock_own_cpu(cpu_id, Tracked(&mut *lctx));
    proof {
        if ret is Some && kernel_step_boundary_framing(*krnl, mid, *lctx) && kernel_step_boundary_framing(mid, post, *lctx) {
            kernel_step_boundary_framing_trans(*krnl, mid, post, *lctx);
        }
    }
    ret
}

pub fn actor_exit_step_wunlock_own_cpu_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_arr.inv(),
        0 <= cpu_id < NUM_CPUS,
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view_ghost() == Some(cpu_id),
        !(old(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata().process_source() is Dynamic),
        old(krnl).cpu_arr.spec_index(cpu_id).view().wlocked_by(old(lctx)),
        old(krnl).cpu_arr.spec_index(cpu_id).view().inv(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == false,
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).cpu_arr.lock_id_by_index(cpu_id), KernelObjId::Cpu(cpu_id)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_arr.exit_step_wunlock_own_cpu(cpu_id, Tracked(krnl.cpu_op.borrow_mut()), Tracked(&mut *lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}


/// The raw domain invalidation authorized by the actual IOMMU table owner.
pub fn flush_write_held_table_iotlb_keeps_holdings(krnl: &mut KernelK, iommu_table: RwLockPageTableRoot, Tracked(lctx): Tracked<&LocalContext>, iommu_table_perm: Tracked<&LockPerm>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), lctx),
        lctx.kernel_view_locking_state() is Release,
        old(krnl).it_mp.dom().contains(iommu_table),
        typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
        iommu_table_perm.view().state() is WriteLock,
        iommu_table_perm.view().thread_id() == lctx.thread_id(),
        iommu_table_perm.view().lock_id() == old(krnl).it_mp.spec_index(iommu_table).locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), lctx.thread_id()),
{
    assert(krnl.it_mp.perms_wf() && krnl.it_mp.spec_index(iommu_table).is_init() && krnl.it_mp.spec_index(iommu_table).view().inv()) by {
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp); iommu_table_perms_wf_at(krnl.it_mp, iommu_table);
    };
    let did = krnl.it_mp.borrow_typed(iommu_table, Ghost(lctx.iommu_table_lock_map()), Tracked(lctx), iommu_table_perm).did;
    if let Some(d) = did {
        krnl.iommu_tlb.invalidate_iotlb_domain(d, Ghost(*krnl), Tracked(lctx));
        assert(other_threads_holdings_kept(*old(krnl), *krnl, lctx.thread_id())) by {
            let pre = *old(krnl);
            let post = *krnl;
            let actor = lctx.thread_id();
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor);
            reveal(other_threads_holdings_kept);
            assert(table_roots_kept(pre, post, actor)) by {
                reveal(iommu_table_tlb_entries_present);
                broadcast use iommu_root_table_process_wf_table_at, process_iommu_table_wf_table_at;
                iommu_root_table_process_wf_table_at(pre.irt.view(), pre.prc_mp, pre.it_mp, iommu_table);
                process_iommu_table_wf_table_at(pre.prc_mp, pre.it_mp, iommu_table);
            };
        };
    } else {
        proof { kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), lctx.thread_id()); }
    }
}

}
