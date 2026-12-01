//! Verification-only operation prefixes for private CPU mutations.

use super::*;
use crate::kernel::step_boundary_holdings::other_threads_holdings_kept;

verus! {

pub(super) fn cpu_dirty_bitmap_update_implies_other_threads_holdings_kept(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, pcid: Pcid, pair: ProcessPageTablePair,
    Tracked(lctx): Tracked<&LocalContext>, cpu_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap.inv(),
        pcid_valid(pcid),
        cpu_perm.view().state() is WriteLock,
        cpu_perm.view().thread_id() == lctx.thread_id(),
        cpu_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let cpu = krnl.cpu_arr.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(lctx), cpu_perm);
    cpu.tlb_dirty_bitmap.update(pcid, Some(pair));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by { reveal(other_threads_holdings_kept); };
}

pub(super) fn cpu_cr3_write_implies_other_threads_holdings_kept(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, cr3: PageTableRoot, pcid: Pcid, flush: bool, Ghost(next_table): Ghost<Option<RwLockPageTableRoot>>,
    Tracked(lctx): Tracked<&mut LocalContext>, cpu_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_arr.inv(),
        old(krnl).cpu_tlb.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(krnl).cpu_arr.typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().cr3_matches_hardware(),
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        next_table matches Some(ptr) ==> old(krnl).pt_mp.dom().contains(ptr) && old(krnl).pt_mp.spec_index(ptr).view().higher.cr3 == cr3,
        cpu_perm.view().state() is WriteLock,
        cpu_perm.view().thread_id() == old(lctx).thread_id(),
        cpu_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let cpu = krnl.cpu_arr.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), cpu_perm);
    cpu.cr3_pcid.write(cpu_id, cr3, pcid, flush, &mut krnl.cpu_tlb, Ghost(*old(krnl)), Ghost(next_table), Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by { reveal(other_threads_holdings_kept); };
}

pub(super) fn cpu_raw_cr3_write_implies_other_threads_holdings_kept(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, cr3: PageTableRoot, pcid: Pcid, flush: bool, Ghost(next_table): Ghost<Option<RwLockPageTableRoot>>,
    Tracked(lctx): Tracked<&LocalContext>, cpu_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        old(krnl).cpu_tlb.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        lctx.kernel_view_locking_state() is Release,
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        next_table matches Some(ptr) ==> old(krnl).pt_mp.dom().contains(ptr) && old(krnl).pt_mp.spec_index(ptr).view().higher.cr3 == cr3,
        cpu_perm.view().state() is WriteLock,
        cpu_perm.view().thread_id() == lctx.thread_id(),
        cpu_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
        ({
            let before = old(krnl).cpu_arr.spec_index(cpu_id).view().view().cr3_pcid;
            let after = final(krnl).cpu_arr.spec_index(cpu_id).view().view().cr3_pcid;
            &&& after.cr3() == cr3 && after.pcid() == pcid
            &&& after.current_cr3 == before.current_cr3 && after.current_pcid == before.current_pcid
        }),
{
    let cpu = krnl.cpu_arr.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(lctx), cpu_perm);
    krnl.cpu_tlb.write_cr3_pcid(cpu_id, cr3, pcid, flush, &mut cpu.cr3_pcid, Ghost(*old(krnl)), Ghost(next_table), Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by { reveal(other_threads_holdings_kept); };
}

pub(super) fn cpu_raw_park_ipi_implies_other_threads_holdings_kept(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, cr3: PageTableRoot, Tracked(lctx): Tracked<&LocalContext>, cpu_perm: Tracked<&LockPerm>,
) -> (ret: Tracked<TrapFramePerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id != lctx.cpu_id(),
        lctx.kernel_view_locking_state() is Release,
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().cr3_matches_hardware(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread is Some,
        old(krnl).cpu_op.view().view().len() == NUM_CPUS,
        !(old(krnl).cpu_op.view().view()[cpu_id as int] is InStep),
        old(krnl).cpu_trap_frame.view().view().dom().contains(cpu_id),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == cpu_id,
        page_ptr_valid(cr3),
        cpu_perm.view().state() is WriteLock,
        cpu_perm.view().thread_id() == lctx.thread_id(),
        cpu_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let cpu = krnl.cpu_arr.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(lctx), cpu_perm);
    let ret = krnl.cpu_hw_cr3_pcid[cpu_id].ipi_remote_running_to_idle_raw(&mut cpu.cr3_pcid, cpu_id, cr3, Tracked(krnl.cpu_op.borrow_mut()),
        Tracked(cpu.kernel_call_perm.borrow().tracked_borrow()), Ghost(old(krnl).cpu_arr.spec_index(cpu_id).view()), Tracked(lctx), Tracked(krnl.cpu_regs.borrow()),
        Tracked(krnl.cpu_trap_frame.borrow_mut()));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by { reveal(other_threads_holdings_kept); };
    ret
}

pub(super) enum CpuPayloadWrite {
    State(CpuState),
    Process(Option<RwLockProcessPtr>),
    Thread(Option<RwLockThreadPtr>),
    Pagetable(Option<RwLockPageTableRoot>),
    Depth(usize),
}

pub(super) fn cpu_scalar_payload_write_implies_other_threads_holdings_kept(
    section_start: KernelK, krnl: &mut KernelK, cpu_id: CpuId, write: CpuPayloadWrite,
    Tracked(lctx): Tracked<&LocalContext>, cpu_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).cpu_arr.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        cpu_perm.view().state() is WriteLock,
        cpu_perm.view().thread_id() == lctx.thread_id(),
        cpu_perm.view().lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let cpu = krnl.cpu_arr.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(lctx), cpu_perm);
    match write {
        CpuPayloadWrite::State(state) => { cpu.state = state; }
        CpuPayloadWrite::Process(proc) => { cpu.current_process = proc; }
        CpuPayloadWrite::Thread(thread) => { cpu.current_thread = thread; }
        CpuPayloadWrite::Pagetable(table) => { cpu.current_pagetable = table; }
        CpuPayloadWrite::Depth(depth) => { cpu.process_depth = depth; }
    }
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by { reveal(other_threads_holdings_kept); };
}

}
