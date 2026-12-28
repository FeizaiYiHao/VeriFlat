use vstd::prelude::*;
use crate::*;
use super::cpu_cr3_pcid::CpuCr3Pcid;
use super::cpu_fp_control::CpuFpControl;
use super::cpu_hw_cr3_pcid_cells_t::TrustedAtomicUsize;

// Platform implementation: send the maskable running-to-idle IPI to `cpu_id` and spin until it acknowledges. The target
// takes the IPI anywhere outside a kernel step, where its interrupt flag is set; it loads `cr3` with the default PCID,
// marks its next trap exit to divert to the idle loop, and acknowledges.
unsafe extern "C" {
    fn veriflat_ipi_running_to_idle(cpu_id: usize, cr3: usize);
}

verus! {
pub struct AtomicPcidCr3 {
    atomic: TrustedAtomicUsize,
}

impl AtomicPcidCr3 {
    pub closed spec fn view(&self) -> (PageTableRoot, Pcid) { (self.atomic.view() & MEM_MASK as usize, self.atomic.view() & 0xfffusize) }
    pub closed spec fn owner_cpu(&self) -> CpuId { self.atomic.owner_cpu() }
    /// The word holds a valid cr3 and a valid PCID.
    pub closed spec fn inv(&self) -> bool {
        &&& page_ptr_valid(self.view().0)
        &&& pcid_valid(self.view().1)
        // No bits are set outside the cr3 address and PCID fields.
        &&& (self.atomic.view() & !(MEM_MASK as usize | 0xfffusize)) == 0
    }

    /// Boot only, once per cpu: publish `(cr3, pcid)` as the hardware cr3/pcid word of cpu `cpu_id`.
    /// Callable only from the unverified boot glue; `requires false` keeps verified code out.
    pub fn new(cpu_id: CpuId, cr3: PageTableRoot, pcid: Pcid) -> (ret: Self)
        requires false,
        ensures
            ret.inv(),
            ret.view() == (cr3, pcid),
            ret.owner_cpu() == cpu_id,
    {
        let packed = pack_pcid_cr3(cr3, pcid);
        Self { atomic: TrustedAtomicUsize::new(cpu_id, packed) }
    }

    pub fn load(&self, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: (PageTableRoot, Pcid))
        requires
            index_valid(NUM_CPUS, cpu_id),
            self.owner_cpu() == cpu_id,
            old(lctx).lock_phase() is Acquire,
        ensures
            ret == self.view(),
            self.inv() ==> page_ptr_valid(ret.0) && pcid_valid(ret.1),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
    {
        let packed = self.atomic.load(cpu_id, Tracked(&mut *lctx));
        (packed & MEM_MASK as usize, packed & 0xfffusize)
    }

    /// Platform running-to-idle IPI to the remote cpu `cpu_id` that owns this entry: a maskable IPI whose acknowledgement
    /// this cpu awaits. The target takes the IPI once its interrupt flag is set: it is outside a kernel step and has no halt
    /// decided (a marked cpu's own steps all refuse), so it takes it in user mode, on its trap path (the trap layer keeps the
    /// flag clear only within one of its events), or in its idle loop. There it loads `cr3` with the default PCID and marks its next trap
    /// exit to divert to the idle loop; it acknowledges when it enters its idle loop, after it has left the trap path of the
    /// thread it ran. `target_lock` is the target's cpu lock, which the caller write-holds and marked: the target runs a
    /// thread, is not in a kernel step, and every kernel path of it that would lock its own cpu sees the mark and returns at
    /// once, so it reaches its idle loop and the wait ends. This cpu then stores the default context in
    /// the target's hardware cr3/pcid word. Sending the IPI uses the target's kernel-call permission `perm`; the target
    /// rests in `Idle` afterwards. The target's slot of `cpu_trap_frame`, the permission to the trap frame of the thread it
    /// ran, returns to this cpu: the target acknowledges only in its idle loop and no longer touches that frame, which holds
    /// the target's hardware registers if it was in user mode and its saved frame otherwise. When the target's extended registers are enabled,
    /// it resets them to their initial content and disables them before it acknowledges; it does not save them, since the thread it ran never
    /// runs again. The IPI needs the Acquire phase: it opens the section that later clears the mark (`unkill`, which needs
    /// Acquire too), never the section that set it (`mark_kill` needs Release). Everything the target does before it
    /// acknowledges, its own-cpu acquisitions that return at once on the mark and its way to the idle loop, therefore lies
    /// between a recorded state that shows the mark and the end of this section. The store of the target's hardware cr3/pcid
    /// word, made in this Acquire phase, leaves a PCID for the default one, after the target loaded the default cr3: a
    /// flusher that loads the new word skips a flush the target no longer needs, one that loads the old word sends a
    /// spurious one (`TrustedAtomicUsize::store`).
    // TCB: the parking IPI and the store of the target's hardware cr3/pcid word, which hands back the target's sealed `TrapFramePerm`.
    #[verifier::external_body]
    pub(super) fn ipi_remote_running_to_idle_raw(
        &mut self, hardware: &mut CpuCr3Pcid, cpu_id: CpuId, cr3: PageTableRoot, Tracked(cpu_op): Tracked<&mut CpuOpArray>, perm: Tracked<&KernelCallPerm>,
        Ghost(target_lock): Ghost<LockCell<Cpu, (), Option<CpuId>, CPU_HAS_KILL_STATE>>, Tracked(lctx): Tracked<&LocalContext>, Tracked(cpu_regs): Tracked<&CpuRegsArray>,
        Tracked(cpu_trap_frame): Tracked<&mut CpuTrapFrameTable>, fp: &mut CpuFpControl, Tracked(cpu_fp): Tracked<&mut CpuFpArray>,
    ) -> (ret: Tracked<TrapFramePerm>)
        requires
            old(hardware).wf(),
            perm.view().cpu_id() == cpu_id,
            target_lock.being_killed(),
            target_lock.view().view().state is Running,
            target_lock.view().view().current_thrd is Some,
            old(cpu_trap_frame).view().dom().contains(cpu_id),
            !(old(cpu_op).view()[cpu_id as int] is InStep),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id != lctx.cpu_id(),
            page_ptr_valid(cr3),
            old(self).owner_cpu() == cpu_id,
            lctx.lock_phase() is Acquire,
        ensures
            final(hardware).wf(),
            final(hardware).cr3() == cr3,
            final(hardware).pcid() == KERNEL_DEFAULT_PCID,
            final(self).inv(),
            final(self).view() == (cr3, KERNEL_DEFAULT_PCID),
            final(self).owner_cpu() == cpu_id,
            final(cpu_op).view() == old(cpu_op).view().update(cpu_id as int, CpuOpState::Idle),
            final(cpu_op).store_buffers() == old(cpu_op).store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
            final(cpu_op).interrupts() == old(cpu_op).interrupts(),
            final(cpu_op).halt_decided() == old(cpu_op).halt_decided(),
            final(cpu_trap_frame).view() == old(cpu_trap_frame).view().remove(cpu_id),
            ret.view().addr() == old(cpu_trap_frame).view()[cpu_id].addr(),
            ret.view().value() == if old(cpu_op).view()[cpu_id as int] is User { cpu_regs.view()[cpu_id as int] } else { old(cpu_trap_frame).view()[cpu_id].value() },
            !final(fp).on(),
            final(cpu_fp).view() == old(cpu_fp).view().update(cpu_id as int, fp_init_state()),
    {
        unsafe { veriflat_ipi_running_to_idle(cpu_id, cr3); }
        proof { cpu_op.ipi_running_to_idle(cpu_id); }
        hardware.hardware = Ghost((cr3, KERNEL_DEFAULT_PCID));
        hardware.current_cr3 = cr3;
        hardware.current_pcid = KERNEL_DEFAULT_PCID;
        fp.on = Ghost(false);
        self.atomic.store(cpu_id, pack_pcid_cr3(cr3, KERNEL_DEFAULT_PCID), Tracked(lctx));
        Tracked::assume_new()
    }

    /// Publish `(cr3, pcid)` as this cpu's hardware cr3/pcid word. A store that enters a non-default PCID runs inside the critical
    /// section of its `(cpu_id, pcid)` needflush entry, which orders it against the load of a flusher that holds the same entry
    /// (`TrustedAtomicUsize::store`).
    pub fn store(&mut self, cpu_id: CpuId, cr3: PageTableRoot, pcid: Pcid, Tracked(lctx): Tracked<&LocalContext>)
        requires
            index_valid(NUM_CPUS, cpu_id),
            page_ptr_valid(cr3),
            pcid_valid(pcid),
            old(self).owner_cpu() == cpu_id,
            cpu_id == lctx.cpu_id(),
            pcid != KERNEL_DEFAULT_PCID ==> typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
            lctx.lock_phase() is Release,
        ensures
            final(self).inv(),
            final(self).view() == (cr3, pcid),
            final(self).owner_cpu() == old(self).owner_cpu(),
    {
        let packed = pack_pcid_cr3(cr3, pcid);
        self.atomic.store(cpu_id, packed, Tracked(lctx));
    }
}

fn pack_pcid_cr3(cr3: PageTableRoot, pcid: Pcid) -> (ret: usize)
    requires
        page_ptr_valid(cr3),
        pcid_valid(pcid),
    ensures
        ret & MEM_MASK as usize == cr3,
        ret & 0xfffusize == pcid,
        ret & !(MEM_MASK as usize | 0xfffusize) == 0,
{
    assert({
        &&& (cr3 | pcid) & 0x0000_ffff_ffff_f000usize == cr3
        &&& (cr3 | pcid) & 0xfffusize == pcid
        &&& (cr3 | pcid) & !(MEM_MASK as usize | 0xfffusize) == 0
    }) by (bit_vector)
        requires
            cr3 % 4096 == 0,
            cr3 / 4096 < 2 * 1024 * 1024,
            pcid < 4096,
    ;
    cr3 | pcid
}
}
