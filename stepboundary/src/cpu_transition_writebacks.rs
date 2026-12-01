//! Concrete CPU writers under their original lock and execution preconditions.
use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn block_current_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, default_cr3: PageTableRoot, needflush_perm: Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, cpu_lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_arr.inv(),
        old(krnl).cpu_tlb.inv(),
        page_ptr_valid(default_cr3),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(krnl).cpu_arr.typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().wf(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        cpu_lock_perm.view().state() is WriteLock,
        cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).pcid_needflush.inv(),
        old(krnl).pcid_needflush.typed_lock_map_aligned(old(lctx).pcid_needflush_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, KERNEL_DEFAULT_PCID), TypedLockMode::Write),
        old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).inv(),
        needflush_perm.view().state() is WriteLock,
        needflush_perm.view().thread_id() == old(lctx).thread_id(),
        needflush_perm.view().lock_id() == old(krnl).pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread()->Write_lock_id,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_arr.block_current(cpu_id, default_cr3, &mut krnl.cpu_tlb, &mut krnl.pcid_needflush, &mut krnl.cpu_hw_cr3_pcid, Ghost(krnl.cpu_op.view().view()), needflush_perm, Tracked(lctx), cpu_lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn switch_to_thread_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, cr3: PageTableRoot, pcid: Pcid, process_depth: usize, needflush_perm: Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, cpu_lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_arr.inv(),
        old(krnl).cpu_tlb.inv(),
        page_ptr_valid(cr3),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(krnl).cpu_arr.typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().wf(),
        !(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Off),
        cpu_lock_perm.view().state() is WriteLock,
        cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        old(krnl).pcid_needflush.inv(),
        old(krnl).pcid_needflush.typed_lock_map_aligned(old(lctx).pcid_needflush_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
        old(krnl).pcid_needflush.spec_index(cpu_id, pcid).inv(),
        needflush_perm.view().state() is WriteLock,
        needflush_perm.view().thread_id() == old(lctx).thread_id(),
        needflush_perm.view().lock_id() == old(krnl).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.cr3 == cr3,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_arr.switch_to_thread(cpu_id, prc_ptr, thrd_ptr, pagetable_ptr, cr3, pcid, process_depth, &mut krnl.cpu_tlb, &mut krnl.pcid_needflush, &mut krnl.cpu_hw_cr3_pcid, Ghost(*old(krnl)), needflush_perm, Tracked(lctx), cpu_lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn switch_to_thread_same_process_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>, cpu_lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(krnl).cpu_arr.typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().wf(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        cpu_lock_perm.view().state() is WriteLock,
        cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_arr.switch_to_thread_same_process(cpu_id, thrd_ptr, Tracked(lctx), cpu_lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn ipi_remote_running_to_idle_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, default_cr3: PageTableRoot, killer_info: Ghost<KillerInfo>, Tracked(lctx): Tracked<&mut LocalContext>, cpu_lock_perm: Tracked<&LockPerm>,
) -> (ret: Tracked<TrapFramePerm>)
    requires
        old(krnl).inv(),
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_arr.inv(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id),
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        !(old(krnl).cpu_op.view().view()[cpu_id as int] is InStep),
        page_ptr_valid(default_cr3),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id != old(lctx).cpu_id(),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(krnl).cpu_arr.typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().wf(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread is Some,
        old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id),
        cpu_lock_perm.view().state() is WriteLock,
        cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_arr.ipi_remote_running_to_idle(cpu_id, default_cr3, killer_info, &mut krnl.cpu_hw_cr3_pcid, Tracked(krnl.cpu_op.borrow_mut()), Tracked(lctx), cpu_lock_perm, Tracked(krnl.cpu_regs.borrow()), Tracked(krnl.cpu_trap_frame.borrow_mut()));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn transfer_off_cpu_to_container_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: CpuId, container: RwLockContainerPtr, depth: usize, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        old(krnl).cpu_arr.spec_index(index).view().is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), index, TypedLockMode::Write),
        lp.view().lock_id() == old(krnl).cpu_arr.spec_index(index).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(index).view().view().wf(),
        old(krnl).cpu_arr.spec_index(index).view().view().view().state is Off,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let cpu = krnl.cpu_arr.borrow_mut_typed(index, Ghost(lctx.cpu_lock_map()), Tracked(lctx), lp);
    cpu.transfer_off_cpu_to_container(container, depth);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn transfer_idle_cpu_to_container_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: CpuId, container: RwLockContainerPtr, depth: usize, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        old(krnl).cpu_arr.spec_index(index).view().is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), index, TypedLockMode::Write),
        lp.view().lock_id() == old(krnl).cpu_arr.spec_index(index).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(index).view().view().wf(),
        old(krnl).cpu_arr.spec_index(index).view().view().view().state is Idle,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let cpu = krnl.cpu_arr.borrow_mut_typed(index, Ghost(lctx.cpu_lock_map()), Tracked(lctx), lp);
    cpu.transfer_idle_cpu_to_container(container, depth);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn publish_idle_from_off_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: CpuId, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        old(krnl).cpu_arr.spec_index(index).view().is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), index, TypedLockMode::Write),
        lp.view().lock_id() == old(krnl).cpu_arr.spec_index(index).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(index).view().view().wf(),
        old(krnl).cpu_arr.spec_index(index).view().view().view().state is Off,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let cpu = krnl.cpu_arr.borrow_mut_typed(index, Ghost(lctx.cpu_lock_map()), Tracked(lctx), lp);
    cpu.publish_idle_from_off();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn publish_off_from_idle_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: CpuId, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        old(krnl).cpu_arr.spec_index(index).view().is_init(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), index, TypedLockMode::Write),
        lp.view().lock_id() == old(krnl).cpu_arr.spec_index(index).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_arr.spec_index(index).view().view().wf(),
        old(krnl).cpu_arr.spec_index(index).view().view().view().state is Idle,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let cpu = krnl.cpu_arr.borrow_mut_typed(index, Ghost(lctx.cpu_lock_map()), Tracked(lctx), lp);
    cpu.publish_off_from_idle();
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_mark_kill_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: CpuId, killer_info: Ghost<KillerInfo>, Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().process_source() is Dynamic),
        old(krnl).cpu_arr.spec_index(index).view().wlocked_by(lctx),
        !old(krnl).cpu_arr.spec_index(index).view().being_killed(),
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_arr.mark_kill(index, Tracked(lctx), killer_info);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_unkill_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: CpuId, Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, index),
        old(krnl).cpu_arr.spec_index(index).view().wlocked_by(lctx),
        old(krnl).cpu_arr.spec_index(index).view().being_killed(),
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
        old(krnl).cpu_op.view().view().len() == NUM_CPUS
            && old(krnl).cpu_op.view().view()[index as int] is Idle && old(krnl).cpu_arr.spec_index(index).view().view().view().state is Running
            ==> !cpu_op_wf(final(krnl).cpu_op.view().view(), final(krnl).cpu_arr),
{
    krnl.cpu_arr.unkill(index, Tracked(lctx));
    proof {
        if old(krnl).cpu_op.view().view().len() == NUM_CPUS
            && old(krnl).cpu_op.view().view()[index as int] is Idle && old(krnl).cpu_arr.spec_index(index).view().view().view().state is Running {
            assert(!cpu_op_wf(krnl.cpu_op.view().view(), krnl.cpu_arr)) by {
                if cpu_op_wf(krnl.cpu_op.view().view(), krnl.cpu_arr) { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, index); }
            };
        }
    }
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_wlock_unless_killed_cli_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().process_source() is Dynamic),
        wlock_requires(old(krnl).cpu_arr.spec_index(index).view(), old(lctx)),
        !old(krnl).cpu_arr.spec_index(index).view().being_killed() ==> old(lctx).lock_id_acyclic(old(krnl).cpu_arr.lock_id_by_index(index)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_arr.wlock_unless_killed_cli(index, Tracked(lctx), Ghost(KernelObjId::Cpu(index)));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn cpu_wunlock_sti_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, index: CpuId, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().process_source() is Dynamic),
        old(krnl).cpu_arr.spec_index(index).view().wlocked_by(old(lctx)),
        old(krnl).cpu_arr.spec_index(index).view().inv(),
        old(krnl).cpu_arr.spec_index(index).view().being_killed() == false,
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(index).view().locking_thread() -> Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).cpu_arr.lock_id_by_index(index), KernelObjId::Cpu(index)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_arr.wunlock_sti(index, Tracked(lctx), lock_perm, Ghost(KernelObjId::Cpu(index)));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// The CPU holder record changes while the actor has the matching exclusive permission.
pub fn cpu_set_ghost_implies_other_threads_holdings_kept(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, Ghost(holder): Ghost<Option<CpuId>>,
    Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().wlocked_by(lctx),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        lock_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_arr.set_ghost(cpu_id, Ghost(holder), Tracked(lctx), lock_perm);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by { reveal(other_threads_holdings_kept); };
}

pub fn raw_pcid_needflush_clear_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, pcid: Pcid,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(needflush_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        pcid_needflush_wf(old(krnl).pcid_needflush),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        old(krnl).pcid_needflush.typed_lock_map_aligned(lctx.pcid_needflush_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
        needflush_lock_perm.state() is WriteLock,
        needflush_lock_perm.thread_id() == lctx.thread_id(),
        needflush_lock_perm.lock_id() == old(krnl).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
        *final(krnl) == (KernelK { pcid_needflush: final(krnl).pcid_needflush, ..*old(krnl) }),
        final(krnl).pcid_needflush.spec_index(cpu_id, pcid).view()
            == (PcidNeedFlush { needflush: false, ..old(krnl).pcid_needflush.spec_index(cpu_id, pcid).view() }),
{
    proof {
        pcid_needflush_wf_implies_array_inv(krnl.pcid_needflush);
        pcid_needflush_wf_at(krnl.pcid_needflush, cpu_id, pcid);
    }
    let entry = krnl.pcid_needflush.borrow_mut_typed(
        cpu_id, pcid, Ghost(lctx.pcid_needflush_lock_map()), Tracked(lctx), Tracked(needflush_lock_perm),
    );
    entry.set(false);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
