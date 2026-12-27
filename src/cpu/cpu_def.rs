use vstd::prelude::*;
use crate::*;
use super::cpu_cr3_pcid::CpuCr3Pcid;
use super::cpu_fp_control::CpuFpControl;
use super::cpu_def_eof::*;
use super::cpu_cells_t::*;
use vstd::simple_pptr::*;
verus! {
#[derive(Clone, Copy)]
pub enum CpuState {
    Running,
    Idle,
    Off,
}

#[derive(Clone, Copy, Debug)]
pub struct ProcessPageTablePair {
    pub prc_ptr: RwLockProcessPtr,
    pub pt_ptr: RwLockPageTableRoot,
}

/// Cache-line aligned so the fields written on every thread switch never share a line with another cpu's lock cell.
#[repr(align(64))]
pub struct Cpu {
    owning_ctn: RwLockContainerPtr,
    state: CpuState,
    current_prc: Option<RwLockProcessPtr>,
    current_thrd: Option<RwLockThreadPtr>,
    current_pt: Option<RwLockPageTableRoot>,
    cr3_pcid: CpuCr3Pcid,
    fp: CpuFpControl,
    /// For each user PCID, the process and page table whose translations this cpu may cache under it; `None` when it
    /// caches none.
    tlb_dirty_map: BitMap<Option<ProcessPageTablePair>, PCID_MAX>,
    ctn_depth: usize,
    prc_depth: usize,
    /// This cpu's kernel-call permission while the cpu is outside a kernel step; inside one it sits in the local context.
    kernel_call_perm: Tracked<Option<KernelCallPerm>>,
}

pub ghost struct CpuView {
    pub owning_ctn: RwLockContainerPtr,
    pub state: CpuState,
    pub current_prc: Option<RwLockProcessPtr>,
    pub current_thrd: Option<RwLockThreadPtr>,

    /// None selects the kernel's default page table.
    pub current_pt: Option<RwLockPageTableRoot>,
    pub current_cr3: PageTableRoot,
    pub current_pcid: Pcid,
    /// The cpu's extended registers are enabled (CR0.TS clear); they then hold its current thread's content.
    pub fp_on: bool,

    /// For each user PCID, the process and page table whose translations this cpu may cache under it; `None` when it
    /// caches none.
    pub tlb_dirty_map: BitMap<Option<ProcessPageTablePair>, PCID_MAX>,
    /// Depth of `owning_ctn`; the container component of the cpu's lock id unless the cpu is Off.
    pub ctn_depth: usize,
    pub prc_depth: usize,
}

pub ghost struct CpuU {
    pub lock_state: LockStateU,
    pub owning_ctn: RwLockContainerPtr,
    pub state: CpuState,
    pub current_prc: Option<RwLockProcessPtr>,
    pub current_thrd: Option<RwLockThreadPtr>,
    pub being_killed: bool,
    pub op: CpuOpState,
}

impl Cpu {
    fn new_quiescent(owning_container: RwLockContainerPtr, container_depth: usize, state: CpuState, default_cr3: PageTableRoot, cpu_id: CpuId,
        Tracked(call_perm): Tracked<KernelCallPerm>) -> (ret: Self)
        requires
            state is Idle || state is Off,
            page_ptr_valid(default_cr3),
            index_valid(NUM_CPUS, cpu_id),
            call_perm.cpu_id() == cpu_id,
        ensures
            ret.kernel_call_perm() == Some(cpu_id),
            ret.inv(),
            ret.view().owning_ctn == owning_container,
            ret.view().ctn_depth == container_depth,
            ret.view().state == state,
            ret.view().current_prc is None,
            ret.view().current_thrd is None,
            ret.view().current_pt is None,
            ret.view().current_cr3 == default_cr3,
            ret.view().current_pcid == KERNEL_DEFAULT_PCID,
            !ret.view().fp_on,
            forall|pcid: Pcid| #![trigger ret.tlb_dirty_map().spec_index(pcid)] pcid_valid(pcid) ==> ret.tlb_dirty_map().spec_index(pcid) is None,
    {
        Self {
            owning_ctn: owning_container, state, current_prc: None, current_thrd: None, current_pt: None,
            cr3_pcid: CpuCr3Pcid::new(default_cr3, KERNEL_DEFAULT_PCID), fp: CpuFpControl::new_disabled(), tlb_dirty_map: BitMap::new_with_init_value(None),
            ctn_depth: container_depth, prc_depth: 0, kernel_call_perm: Tracked(Some(call_perm)),
        }
    }

    fn new_idle(owning_container: RwLockContainerPtr, container_depth: usize, default_cr3: PageTableRoot, cpu_id: CpuId,
        Tracked(call_perm): Tracked<KernelCallPerm>) -> (ret: Self)
        requires
            page_ptr_valid(default_cr3),
            index_valid(NUM_CPUS, cpu_id),
            call_perm.cpu_id() == cpu_id,
        ensures
            ret.kernel_call_perm() == Some(cpu_id),
            ret.inv(),
            ret.view().owning_ctn == owning_container,
            ret.view().ctn_depth == container_depth,
            ret.view().state is Idle,
            ret.view().current_prc is None,
            ret.view().current_thrd is None,
            ret.view().current_pt is None,
            ret.view().current_cr3 == default_cr3,
            ret.view().current_pcid == KERNEL_DEFAULT_PCID,
            !ret.view().fp_on,
            forall|pcid: Pcid| #![trigger ret.tlb_dirty_map().spec_index(pcid)] pcid_valid(pcid) ==> ret.tlb_dirty_map().spec_index(pcid) is None,
    {
        Self::new_quiescent(owning_container, container_depth, CpuState::Idle, default_cr3, cpu_id, Tracked(call_perm))
    }

    fn new_off(owning_container: RwLockContainerPtr, container_depth: usize, default_cr3: PageTableRoot, cpu_id: CpuId,
        Tracked(call_perm): Tracked<KernelCallPerm>) -> (ret: Self)
        requires
            page_ptr_valid(default_cr3),
            index_valid(NUM_CPUS, cpu_id),
            call_perm.cpu_id() == cpu_id,
        ensures
            ret.kernel_call_perm() == Some(cpu_id),
            ret.inv(),
            ret.view().owning_ctn == owning_container,
            ret.view().ctn_depth == container_depth,
            ret.view().state is Off,
            ret.view().current_prc is None,
            ret.view().current_thrd is None,
            ret.view().current_pt is None,
            ret.view().current_cr3 == default_cr3,
            ret.view().current_pcid == KERNEL_DEFAULT_PCID,
            !ret.view().fp_on,
            forall|pcid: Pcid| #![trigger ret.tlb_dirty_map().spec_index(pcid)] pcid_valid(pcid) ==> ret.tlb_dirty_map().spec_index(pcid) is None,
    {
        Self::new_quiescent(owning_container, container_depth, CpuState::Off, default_cr3, cpu_id, Tracked(call_perm))
    }

    /// Callable only from the unverified boot glue; `requires false` keeps verified code out.
    pub fn new_boot_array(owning_container: RwLockContainerPtr, default_cr3: PageTableRoot,
        Tracked(boot_call_perms): Tracked<Map<CpuId, KernelCallPerm>>) -> (ret: CpuLockedArray)
        requires
            false,
            forall|cpu_id: CpuId|
                #![trigger boot_call_perms.dom().contains(cpu_id)]
                index_valid(NUM_CPUS, cpu_id) ==> boot_call_perms.dom().contains(cpu_id) && boot_call_perms[cpu_id].cpu_id() == cpu_id,
        ensures
            ret.inv(),
            forall|cpu_id: CpuId|
                #![trigger ret.spec_index(cpu_id)]
                index_valid(NUM_CPUS, cpu_id) ==> {
                    &&& ret.spec_index(cpu_id).view().inv()
                    &&& !ret.spec_index(cpu_id).view().locked()
                    &&& !ret.spec_index(cpu_id).view().being_killed()
                    &&& ret.spec_index(cpu_id).view().view_ghost() is None
                    &&& ret.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id)
                    &&& ret.spec_index(cpu_id).view().view().view().owning_ctn == owning_container
                    &&& ret.spec_index(cpu_id).view().view().view().ctn_depth == 0
                    &&& ret.spec_index(cpu_id).view().view().view().state == if cpu_id == 0 { CpuState::Idle } else { CpuState::Off }
                    &&& ret.spec_index(cpu_id).view().view().view().current_cr3 == default_cr3
                    &&& ret.spec_index(cpu_id).view().view().view().current_pcid == KERNEL_DEFAULT_PCID
                    &&& !ret.spec_index(cpu_id).view().view().view().fp_on
                },
    {
        let tracked mut perms = Map::<int, LockObjPerm<Cpu, (), Option<CpuId>, CPU_HAS_KILL_STATE>>::tracked_empty();
        let tracked mut call_perms = boot_call_perms;
        let mut cpu_id = 0;
        while cpu_id < NUM_CPUS
            invariant
                0 <= cpu_id <= NUM_CPUS,
                page_ptr_valid(default_cr3),
                forall|c: CpuId|
                    #![trigger call_perms.dom().contains(c)]
                    cpu_id <= c < NUM_CPUS ==> call_perms.dom().contains(c) && call_perms[c].cpu_id() == c,
                forall|i: int| #![trigger perms.dom().contains(i)] perms.dom().contains(i) <==> 0 <= i < cpu_id,
                forall|old_cpu: int|
                    #![trigger perms.index(old_cpu)]
                    0 <= old_cpu < cpu_id ==> {
                        &&& perms.index(old_cpu).is_init()
                        &&& perms.index(old_cpu).addr() == lock_cell_addr::<LockCell<Cpu, (), Option<CpuId>, CPU_HAS_KILL_STATE>>(cpu_cells_base_spec(), old_cpu)
                        &&& perms.index(old_cpu).value().inv()
                        &&& !perms.index(old_cpu).value().locked()
                        &&& !perms.index(old_cpu).value().being_killed()
                        &&& perms.index(old_cpu).value().view_ghost() is None
                        &&& perms.index(old_cpu).value().view().kernel_call_perm() == Some(old_cpu as CpuId)
                        &&& perms.index(old_cpu).value().view().view().owning_ctn == owning_container
                        &&& perms.index(old_cpu).value().view().view().ctn_depth == 0
                        &&& perms.index(old_cpu).value().view().view().state == if old_cpu == 0 { CpuState::Idle } else { CpuState::Off }
                        &&& perms.index(old_cpu).value().view().view().current_cr3 == default_cr3
                        &&& perms.index(old_cpu).value().view().view().current_pcid == KERNEL_DEFAULT_PCID
                        &&& !perms.index(old_cpu).value().view().view().fp_on
                    },
            decreases NUM_CPUS - cpu_id,
        {
            let tracked call_perm = call_perms.tracked_remove(cpu_id);
            let cpu = if cpu_id == 0 {
                Self::new_idle(owning_container, 0, default_cr3, cpu_id, Tracked(call_perm))
            } else {
                Self::new_off(owning_container, 0, default_cr3, cpu_id, Tracked(call_perm))
            };
            let Tracked(cell) = cpu_cell_init(cpu_id, LockCell::new_unlocked(cpu, (), Ghost(None)));
            proof { perms.tracked_insert(cpu_id as int, cell); }
            cpu_id = cpu_id + 1;
        }
        LockedArray::from_token_cells(TokenCells { perms: Tracked(perms) })
    }

    pub closed spec fn view(&self) -> CpuView {
        CpuView {
            owning_ctn: self.owning_ctn, state: self.state, current_prc: self.current_prc, current_thrd: self.current_thrd,
            current_pt: self.current_pt, current_cr3: self.cr3_pcid.cr3(), current_pcid: self.cr3_pcid.pcid(), fp_on: self.fp.on(),
            tlb_dirty_map: self.tlb_dirty_map, ctn_depth: self.ctn_depth, prc_depth: self.prc_depth,
        }
    }

    /// The cpu whose kernel-call permission this object holds; `None` while that cpu is inside a kernel step.
    pub closed spec fn kernel_call_perm(&self) -> Option<CpuId> {
        match self.kernel_call_perm.view() { Some(perm) => Some(perm.cpu_id()), None => None }
    }

    /// Hands this object's kernel-call permission to the cpu entering a kernel step.
    pub(crate) proof fn take_kernel_call_perm(tracked &mut self) -> (tracked ret: KernelCallPerm)
        requires
            old(self).kernel_call_perm() is Some,
        ensures
            Some(ret.cpu_id()) == old(self).kernel_call_perm(),
            final(self).kernel_call_perm() is None,
            final(self).view() == old(self).view(),
            final(self).cr3_matches_hardware() == old(self).cr3_matches_hardware(),
    { self.kernel_call_perm.borrow_mut().tracked_take() }

    /// Takes back the kernel-call permission of cpu `cpu_id`, which this object holds outside that cpu's kernel steps.
    pub(crate) proof fn put_kernel_call_perm(tracked &mut self, cpu_id: CpuId, tracked perm: KernelCallPerm)
        requires
            old(self).kernel_call_perm() is None,
            perm.cpu_id() == cpu_id,
        ensures
            final(self).kernel_call_perm() == Some(cpu_id),
            final(self).view() == old(self).view(),
            final(self).cr3_matches_hardware() == old(self).cr3_matches_hardware(),
    {
        let tracked mut slot = Some(perm);
        vstd::modes::tracked_swap(self.kernel_call_perm.borrow_mut(), &mut slot);
    }

    pub open spec fn spec_state(&self) -> CpuState { self.view().state }

    #[verifier(when_used_as_spec(spec_state))]
    pub fn state(&self) -> (ret: CpuState)
        ensures
            ret == self.state(),
    {
        self.state
    }

    pub open spec fn spec_owning_container(&self) -> RwLockContainerPtr { self.view().owning_ctn }

    #[verifier(when_used_as_spec(spec_owning_container))]
    pub fn owning_container(&self) -> (ret: RwLockContainerPtr)
        ensures
            ret == self.owning_container(),
    {
        self.owning_ctn
    }

    pub open spec fn spec_current_process(&self) -> Option<RwLockProcessPtr> { self.view().current_prc }

    #[verifier(when_used_as_spec(spec_current_process))]
    pub fn current_process(&self) -> (ret: Option<RwLockProcessPtr>)
        ensures
            ret == self.current_process(),
    {
        self.current_prc
    }

    /// Depth of the current process; the concrete process owner this cpu requests for a dynamic container lock.
    pub fn process_depth(&self) -> (ret: usize)
        ensures
            ret == self.view().prc_depth,
    {
        self.prc_depth
    }

    pub open spec fn spec_current_thread(&self) -> Option<RwLockThreadPtr> { self.view().current_thrd }

    #[verifier(when_used_as_spec(spec_current_thread))]
    pub fn current_thread(&self) -> (ret: Option<RwLockThreadPtr>)
        ensures
            ret == self.current_thread(),
    {
        self.current_thrd
    }

    /// Flushes this cpu's current `(cpu_id, pcid)`; the walker may refill it at once with present leaves of the table the
    /// cpu runs, as `k` records it.
    pub fn flush_current_tlb(&mut self, cpu_id: CpuId, cr3: PageTableRoot, pcid: Pcid, tlb: &mut CpuTLB, Ghost(k): Ghost<KernelK>, Tracked(lctx): Tracked<&LocalContext>)
        requires
            old(tlb).inv(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == lctx.cpu_id(),
            page_ptr_valid(cr3),
            pcid_valid(pcid),
            old(self).view().current_cr3 == cr3,
            old(self).view().current_pcid == pcid,
            lctx.lock_phase() is Release,
            old(self).view().current_pt matches Some(ptr) ==> k.pt_mp.dom().contains(ptr) && k.pt_mp.spec_index(ptr).view().higher.cr3 == cr3,
        ensures
            *final(self) == *old(self),
            final(tlb).inv(),
            forall|c: CpuId, p: Pcid|
                #![trigger final(tlb).spec_index((c, p))] #![trigger old(tlb).spec_index((c, p))] #![trigger final(tlb).structure_cache((c, p))] #![trigger old(tlb).structure_cache((c, p))]
                index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid)
                    ==> final(tlb).spec_index((c, p)) == old(tlb).spec_index((c, p)) && final(tlb).structure_cache((c, p)) == old(tlb).structure_cache((c, p)),
            final(tlb).view() == old(tlb).view().insert((cpu_id, pcid), final(tlb).spec_index((cpu_id, pcid))),
            final(tlb).structure_caches() == old(tlb).structure_caches().insert((cpu_id, pcid), final(tlb).structure_cache((cpu_id, pcid))),
            match old(self).view().current_pt {
                Some(ptr) => single_tlb_subset_of_present_pagetable(final(tlb).spec_index((cpu_id, pcid)), whole_pagetable(k.pt_mp, k.pt_lower.view(), ptr))
                    && single_structure_cache_subset_of_present_pagetable(final(tlb).structure_cache((cpu_id, pcid)), whole_pagetable(k.pt_mp, k.pt_lower.view(), ptr)),
                None => final(tlb).spec_index((cpu_id, pcid)).is_empty() && final(tlb).structure_cache((cpu_id, pcid)).is_empty(),
            },
    {
        self.cr3_pcid.flush_current(cpu_id, cr3, pcid, tlb, Ghost(k), Ghost(self.view().current_pt), Tracked(lctx));
    }

    /// The cpu's exec copy of (cr3, pcid) matches the physical register whenever the cpu is unlocked.
    pub closed spec fn cr3_matches_hardware(&self) -> bool { self.cr3_pcid.wf() }

    /// The cpu's current process, thread, and page table agree with its state, a cpu without a thread has its extended registers disabled, and an
    /// off cpu has no dirty entry.
    pub open spec fn wf(&self) -> bool {
        let cpu = self.view();
        &&& self.cr3_matches_hardware()
        // An off or idle cpu runs no process and no thread.
        &&& cpu.state is Off ==> (cpu.current_prc is None && cpu.current_thrd is None)
        &&& cpu.state is Idle ==> (cpu.current_prc is None && cpu.current_thrd is None)
        // A cpu that runs no thread has its extended registers disabled.
        &&& cpu.current_thrd is None
            ==>
            !cpu.fp_on
        // An off cpu has no dirty entry for a user PCID.
        &&& (cpu.state is Off ==> forall|pcid: Pcid|
            #![trigger self.tlb_dirty_map().spec_index(pcid)]
            pcid_valid(pcid)
                && pcid != KERNEL_DEFAULT_PCID
                ==>
                self.tlb_dirty_map().spec_index(pcid) is None)
        &&& cpu.state is Running ==> (cpu.current_prc is Some && cpu.current_thrd is Some)
        &&& (cpu.current_prc is None) == (cpu.current_thrd is None)
        // No current process means the kernel page table.
        &&& (cpu.current_prc is None) == (cpu.current_pt is None)
        &&& cpu.tlb_dirty_map.inv()
    }

    pub open spec fn tlb_dirty_map(&self) -> Map<Pcid, Option<ProcessPageTablePair>> { self.view().tlb_dirty_map.view() }

    pub fn transfer_off_cpu_to_container(&mut self, container: RwLockContainerPtr, depth: usize)
        requires
            old(self).wf(),
            old(self).view().state is Off,
        ensures
            final(self).wf(),
            final(self).view() == (CpuView { owning_ctn: container, ctn_depth: depth, ..old(self).view() }),
            final(self).kernel_call_perm() == old(self).kernel_call_perm(),
    {
        self.owning_ctn = container;
        self.ctn_depth = depth;
    }

    /// Moves an Idle cpu to `container` at `depth`; it stays Idle with no current process or thread.
    pub fn transfer_idle_cpu_to_container(&mut self, container: RwLockContainerPtr, depth: usize)
        requires
            old(self).wf(),
            old(self).view().state is Idle,
        ensures
            final(self).wf(),
            final(self).view() == (CpuView { owning_ctn: container, ctn_depth: depth, ..old(self).view() }),
            final(self).kernel_call_perm() == old(self).kernel_call_perm(),
    {
        self.owning_ctn = container;
        self.ctn_depth = depth;
    }

    pub fn publish_idle_from_off(&mut self)
        requires
            old(self).wf(),
            old(self).view().state is Off,
        ensures
            final(self).wf(),
            final(self).view() == (CpuView { state: CpuState::Idle, ..old(self).view() }),
            final(self).kernel_call_perm() == old(self).kernel_call_perm(),
    {
        self.state = CpuState::Idle;
    }

    /// Publish Off from Idle with an empty dirty map; the caller has flushed every non-default PCID of this cpu.
    pub fn publish_off_from_idle(&mut self)
        requires
            old(self).wf(),
            old(self).view().state is Idle,
        ensures
            final(self).wf(),
            final(self).view() == (CpuView { state: CpuState::Off, tlb_dirty_map: final(self).view().tlb_dirty_map, ..old(self).view() }),
            forall|pcid: Pcid| #![trigger final(self).tlb_dirty_map().spec_index(pcid)] pcid_valid(pcid) ==> final(self).tlb_dirty_map().spec_index(pcid) is None,
            final(self).kernel_call_perm() == old(self).kernel_call_perm(),
    {
        self.state = CpuState::Off;
        self.tlb_dirty_map = BitMap::new_with_init_value(None);
    }
}

impl CpuLockedArray {
    /// TCB: write-lock the own cpu `cpu_id` unless a killer marked it, and enter its kernel step. When the lock is granted
    /// the cpu clears its interrupt flag under the lock guard (`cli`, `veriflat_disable_interrupts`; a round that loses
    /// sets it again: the trap layer calls every verified entry with the flag set, TrustedBase §6.1); the lock then records
    /// the cpu as holder, the cpu's kernel-call permission moves from the cpu object into the local context, and its running
    /// state becomes InStep. A marked cpu returns `None` at once and nothing changes.
    #[verifier::external_body]
    pub fn wlock_own_cpu_enter_step(&mut self, cpu_id: CpuId, Tracked(cpu_op): Tracked<&mut CpuOpArray>, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            0 <= cpu_id < NUM_CPUS,
            cpu_id == old(lctx).cpu_id(),
            !old(self).spec_index(cpu_id).view().locked() ==> old(self).spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id),
            !(old(self).spec_index(cpu_id).view().view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(cpu_id).view().view_rodata().process_source() is Dynamic),
            wlock_requires(old(self).spec_index(cpu_id).view(), old(lctx)),
            !old(self).spec_index(cpu_id).view().being_killed() ==> old(lctx).lock_id_acyclic(old(self).lock_id_by_index(cpu_id)),
        ensures
            final(self).inv(),
            final(self).view().len() == old(self).view().len(),
            final(self).entries_unchanged_except(old(self), cpu_id),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            (ret is None) == old(self).spec_index(cpu_id).view().being_killed(),
            ret is None ==> *final(self) == *old(self) && *final(lctx) == *old(lctx) && *final(cpu_op) == *old(cpu_op),
            ret is Some ==> {
                let pre = old(self).spec_index(cpu_id).view();
                let post = final(self).spec_index(cpu_id).view();
                let perm = ret->Some_0.view();
                &&& post.wlocked_by(final(lctx))
                &&& post.locking_thread() == RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: perm.token() }
                &&& post.inv()
                &&& post.view().view() == pre.view().view()
                &&& post.view().wf() == pre.view().wf()
                &&& post.view().kernel_call_perm() is None
                &&& post.view_rodata() == pre.view_rodata()
                &&& post.view_ghost() == Some(cpu_id)
                &&& post.being_killed() == pre.being_killed()
                &&& post.killer_info() == pre.killer_info()
                &&& post.control() == pre.control()
                &&& pre.locked() == false
                &&& perm.state() is WriteLock
                &&& post.locking_thread()->Write_lock_id == perm.token()
                &&& perm.lock_id() == old(self).lock_id_by_index(cpu_id)
                &&& perm.thread_id() == final(lctx).thread_id()
            },
            ret is Some ==> lock_ensures(old(lctx), final(lctx), old(self).lock_id_by_index(cpu_id), KernelObjId::Cpu(cpu_id)),
            ret is Some ==> final(lctx).kernel_call_perm() == Some(cpu_id),
            ret is Some ==> final(cpu_op).view() == old(cpu_op).view().update(cpu_id as int, CpuOpState::InStep),
            ret is Some ==> final(cpu_op).store_buffers() == old(cpu_op).store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
            ret is Some ==> final(cpu_op).interrupts() == old(cpu_op).interrupts().update(cpu_id as int, CpuInterruptState { interrupt_flag: false, halted: false, ..old(cpu_op).interrupts()[cpu_id as int] }),
            ret is Some ==> final(cpu_op).halt_decided() == old(cpu_op).halt_decided().update(cpu_id as int, false),
            ret is Some ==> cpu_present(cpu_id),
    {
        let ret = self.wlock_unless_killed_cli(cpu_id, Tracked(&mut *lctx), Ghost(KernelObjId::Cpu(cpu_id)));
        if ret.is_none() {
            return None;
        }
        let Tracked(perm) = ret.unwrap();
        self.set_ghost(cpu_id, Ghost(Some(cpu_id)), Tracked(&*lctx), Tracked(&perm));
        let cpu = self.borrow_mut(cpu_id, Tracked(&*lctx), Tracked(&perm));
        proof {
            let tracked token = cpu.take_kernel_call_perm();
            lctx.put_kernel_call_perm(Some(token));
            cpu_op.enter_step(cpu_id);
        }
        Some(Tracked(perm))
    }

    /// TCB: leave the kernel step of the own cpu `cpu_id` and release its lock. The cpu's running state becomes the resting
    /// state its scheduling state implies, its kernel-call permission moves from the local context back into the cpu object
    /// (it is there by linearity: only `wlock_own_cpu_enter_step` moves it in), the holder record is cleared, and the
    /// cpu sets its interrupt flag after the release (`sti`, `veriflat_enable_interrupts`).
    #[verifier::external_body]
    pub fn exit_step_wunlock_own_cpu(&mut self, cpu_id: CpuId, Tracked(cpu_op): Tracked<&mut CpuOpArray>, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            0 <= cpu_id < NUM_CPUS,
            cpu_id == old(lctx).cpu_id(),
            old(cpu_op).view()[cpu_id as int] is InStep,
            old(self).spec_index(cpu_id).view().view_ghost() == Some(cpu_id),
            !(old(self).spec_index(cpu_id).view().view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(cpu_id).view().view_rodata().process_source() is Dynamic),
            old(self).spec_index(cpu_id).view().wlocked_by(old(lctx)),
            old(self).spec_index(cpu_id).view().inv(),
            old(self).spec_index(cpu_id).view().being_killed() == false,
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(lctx).lock_entry_contains(old(self).lock_id_by_index(cpu_id), KernelObjId::Cpu(cpu_id)),
        ensures
            final(self).inv(),
            final(self).view().len() == old(self).view().len(),
            final(self).entries_unchanged_except(old(self), cpu_id),
            final(self).lock_id_by_index(cpu_id) == old(self).lock_id_by_index(cpu_id),
            ({
                let pre = old(self).spec_index(cpu_id).view();
                let post = final(self).spec_index(cpu_id).view();
                &&& post.locking_thread() == RwLockState::None
                &&& post.inv()
                &&& post.view().view() == pre.view().view()
                &&& post.view().wf() == pre.view().wf()
                &&& post.view().kernel_call_perm() == Some(cpu_id)
                &&& post.view_rodata() == pre.view_rodata()
                &&& post.view_ghost() is None
                &&& post.being_killed() == pre.being_killed()
                &&& post.killer_info() == pre.killer_info()
                &&& post.control() == pre.control()
            }),
            final(lctx).kernel_call_perm() is None,
            unlock_ensures(old(lctx), final(lctx), KernelObjId::Cpu(cpu_id), old(self).lock_id_by_index(cpu_id)),
            final(cpu_op).view() == old(cpu_op).view().update(cpu_id as int, cpu_op_after_step(old(self).spec_index(cpu_id).view().view().view().state)),
            final(cpu_op).store_buffers() == old(cpu_op).store_buffers(),
            final(cpu_op).interrupts() == old(cpu_op).interrupts().update(cpu_id as int, CpuInterruptState { interrupt_flag: true, ..old(cpu_op).interrupts()[cpu_id as int] }),
            final(cpu_op).halt_decided() == old(cpu_op).halt_decided(),
    {
        let Tracked(lock_perm) = lock_perm;
        let cpu = self.borrow_mut(cpu_id, Tracked(&*lctx), Tracked(&lock_perm));
        proof {
            cpu_op.exit_step(cpu_id, cpu.state);
            let tracked slot = lctx.take_kernel_call_perm();
            cpu.put_kernel_call_perm(cpu_id, slot.tracked_unwrap());
        }
        self.set_ghost(cpu_id, Ghost(None), Tracked(&*lctx), Tracked(&lock_perm));
        self.wunlock_sti(cpu_id, Tracked(&mut *lctx), Tracked(lock_perm), Ghost(KernelObjId::Cpu(cpu_id)));
    }

    /// TCB: as `exit_step_wunlock_own_cpu`, but the cpu leaves its interrupt flag clear (the release is not followed by
    /// `sti`) and its halt decided. Only for an Idle or Off cpu whose trap layer executes `sti; hlt` next
    /// (`halt_until_interrupt`).
    #[verifier::external_body]
    pub fn exit_step_wunlock_own_cpu_for_halt(&mut self, cpu_id: CpuId, Tracked(cpu_op): Tracked<&mut CpuOpArray>, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            0 <= cpu_id < NUM_CPUS,
            cpu_id == old(lctx).cpu_id(),
            old(cpu_op).view()[cpu_id as int] is InStep,
            !(old(self).spec_index(cpu_id).view().view().view().state is Running),
            old(self).spec_index(cpu_id).view().view_ghost() == Some(cpu_id),
            !(old(self).spec_index(cpu_id).view().view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(cpu_id).view().view_rodata().process_source() is Dynamic),
            old(self).spec_index(cpu_id).view().wlocked_by(old(lctx)),
            old(self).spec_index(cpu_id).view().inv(),
            old(self).spec_index(cpu_id).view().being_killed() == false,
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(lctx).lock_entry_contains(old(self).lock_id_by_index(cpu_id), KernelObjId::Cpu(cpu_id)),
        ensures
            final(self).inv(),
            final(self).view().len() == old(self).view().len(),
            final(self).entries_unchanged_except(old(self), cpu_id),
            final(self).lock_id_by_index(cpu_id) == old(self).lock_id_by_index(cpu_id),
            ({
                let pre = old(self).spec_index(cpu_id).view();
                let post = final(self).spec_index(cpu_id).view();
                &&& post.locking_thread() == RwLockState::None
                &&& post.inv()
                &&& post.view().view() == pre.view().view()
                &&& post.view().wf() == pre.view().wf()
                &&& post.view().kernel_call_perm() == Some(cpu_id)
                &&& post.view_rodata() == pre.view_rodata()
                &&& post.view_ghost() is None
                &&& post.being_killed() == pre.being_killed()
                &&& post.killer_info() == pre.killer_info()
                &&& post.control() == pre.control()
            }),
            final(lctx).kernel_call_perm() is None,
            unlock_ensures(old(lctx), final(lctx), KernelObjId::Cpu(cpu_id), old(self).lock_id_by_index(cpu_id)),
            final(cpu_op).view() == old(cpu_op).view().update(cpu_id as int, cpu_op_after_step(old(self).spec_index(cpu_id).view().view().view().state)),
            final(cpu_op).store_buffers() == old(cpu_op).store_buffers(),
            final(cpu_op).interrupts() == old(cpu_op).interrupts(),
            final(cpu_op).halt_decided() == old(cpu_op).halt_decided().update(cpu_id as int, true),
    {
        let Tracked(lock_perm) = lock_perm;
        let cpu = self.borrow_mut(cpu_id, Tracked(&*lctx), Tracked(&lock_perm));
        proof {
            cpu_op.exit_step_for_halt(cpu_id, cpu.state);
            let tracked slot = lctx.take_kernel_call_perm();
            cpu.put_kernel_call_perm(cpu_id, slot.tracked_unwrap());
        }
        self.set_ghost(cpu_id, Ghost(None), Tracked(&*lctx), Tracked(&lock_perm));
        self.wunlock(cpu_id, Tracked(&mut *lctx), Tracked(lock_perm), Ghost(KernelObjId::Cpu(cpu_id)));
    }

    /// Idles the own running cpu `cpu_id` on the default page table. Its extended registers, enabled exactly when `enabled` (the leaving
    /// thread uses them), are reset and disabled first, so nothing of that thread stays on the cpu; a thread that does not use them pays only
    /// the test.
    pub fn block_current(&mut self, cpu_id: CpuId, default_cr3: PageTableRoot, tlb: &mut CpuTLB, needflush: &mut PcidNeedFlushArray, hw_cr3_pcid: &mut CpuHwCr3PcidArray,
        Tracked(cpu_op): Tracked<&CpuOpArray>, needflush_perm: Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, cpu_lock_perm: Tracked<&LockPerm>, enabled: bool,
        Tracked(cpu_fp): Tracked<&mut CpuFpArray>)
        requires
            old(self).inv(),
            old(tlb).inv(),
            page_ptr_valid(default_cr3),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(lctx).lock_phase() is Acquire,
            old(self).typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(self).spec_index(cpu_id).view().is_init(),
            old(self).spec_index(cpu_id).view().view().wf(),
            old(self).spec_index(cpu_id).view().view().view().state is Running,
            old(self).spec_index(cpu_id).view().view().view().fp_on == enabled,
            cpu_op.view().spec_index(cpu_id as int) is InStep,
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.view().token() == old(self).spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(needflush).inv(),
            old(needflush).typed_lock_map_aligned(old(lctx).pcid_needflush_lock_map(), old(lctx).thread_id()),
            typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, KERNEL_DEFAULT_PCID), TypedLockMode::Write),
            old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).inv(),
            needflush_perm.view().state() is WriteLock,
            needflush_perm.view().thread_id() == old(lctx).thread_id(),
            needflush_perm.view().token() == old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread()->Write_lock_id,
            old(hw_cr3_pcid)[cpu_id as int].owner_cpu() == cpu_id,
        ensures
            pcid_needflush_wf(*old(needflush)) ==> pcid_needflush_wf(*final(needflush)),
            final(needflush).inv(),
            cpu_hw_cr3_pcid_wf(*old(hw_cr3_pcid), *old(self), *old(needflush), cpu_op.view()) ==> cpu_hw_cr3_pcid_wf(*final(hw_cr3_pcid), *final(self), *final(needflush), cpu_op.view()),
            final(hw_cr3_pcid)[cpu_id as int].inv(),
            final(hw_cr3_pcid)[cpu_id as int].view() == (default_cr3, KERNEL_DEFAULT_PCID),
            final(hw_cr3_pcid)[cpu_id as int].owner_cpu() == old(hw_cr3_pcid)[cpu_id as int].owner_cpu(),
            forall|c: CpuId| #![trigger final(hw_cr3_pcid)[c as int]] #![trigger old(hw_cr3_pcid)[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id ==> final(hw_cr3_pcid)[c as int] == old(hw_cr3_pcid)[c as int],
            final(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).view() == (PcidNeedFlush { needflush: false, ..old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).view() }),
            final(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).is_init(),
            final(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread() == old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).locking_thread(),
            final(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).view_ghost() == old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).view_ghost(),
            final(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).view_rodata() == old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).view_rodata(),
            final(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).being_killed() == old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).being_killed(),
            final(needflush).typed_lock_map_aligned(final(lctx).pcid_needflush_lock_map(), final(lctx).thread_id()),
            final(needflush).entries_unchanged_except(old(needflush), cpu_id, KERNEL_DEFAULT_PCID),
            final(tlb).inv(),
            final(tlb).view() == if old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush { old(tlb).view().insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() }) } else { old(tlb).view() },
            forall|c: CpuId, p: Pcid|
                #![trigger final(tlb).spec_index((c, p))]
                #![trigger old(tlb).spec_index((c, p))]
                index_valid(NUM_CPUS, c) && pcid_valid(p) ==>
                    final(tlb).spec_index((c, p)) == if old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush && c == cpu_id && p == KERNEL_DEFAULT_PCID { SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() } }
                    else { old(tlb).spec_index((c, p)) },
            final(tlb).structure_caches() == if old(needflush).spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush {
                old(tlb).structure_caches().insert((cpu_id, KERNEL_DEFAULT_PCID), final(tlb).structure_cache((cpu_id, KERNEL_DEFAULT_PCID)))
            } else { old(tlb).structure_caches() },
            forall|c: CpuId, p: Pcid| #![trigger final(tlb).structure_cache((c, p))] #![trigger old(tlb).structure_cache((c, p))] index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != KERNEL_DEFAULT_PCID)
                ==> final(tlb).structure_cache((c, p)) == old(tlb).structure_cache((c, p)),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            old(lctx).cpu_lock_map().index(cpu_id).lock_id == old(self).spec_index(cpu_id).lock_id(),
            final(self).inv(),
            final(self).entries_unchanged_except(old(self), cpu_id),
            final(self).spec_index(cpu_id).view().is_init(),
            final(self).spec_index(cpu_id).view().view().wf(),
            final(self).spec_index(cpu_id).view().locking_thread() == old(self).spec_index(cpu_id).view().locking_thread(),
            final(self).spec_index(cpu_id).view().being_killed() == old(self).spec_index(cpu_id).view().being_killed(),
            final(self).spec_index(cpu_id).view().killer_info() == old(self).spec_index(cpu_id).view().killer_info(),
            final(self).spec_index(cpu_id).view().view_rodata() == old(self).spec_index(cpu_id).view().view_rodata(),
            final(self).spec_index(cpu_id).view().view_ghost() == old(self).spec_index(cpu_id).view().view_ghost(),
            final(self).typed_lock_map_aligned(old(lctx).cpu_lock_map().insert(cpu_id, TypedHeldLock { lock_id: final(self).spec_index(cpu_id).lock_id(), mode: TypedLockMode::Write }), final(lctx).thread_id()),
            final(self).spec_index(cpu_id).view().view().view() == (CpuView {
                state: CpuState::Idle, current_prc: None, current_thrd: None, current_pt: None, current_cr3: default_cr3, current_pcid: KERNEL_DEFAULT_PCID, fp_on: false,
                ..old(self).spec_index(cpu_id).view().view().view()
            }),
            final(self).spec_index(cpu_id).view().view().kernel_call_perm() == old(self).spec_index(cpu_id).view().view().kernel_call_perm(),
            final(cpu_fp).view() == if enabled { old(cpu_fp).view().update(cpu_id as int, fp_init_state()) } else { old(cpu_fp).view() },
    {
        let pending = needflush.borrow_typed(cpu_id, KERNEL_DEFAULT_PCID, Ghost(lctx.pcid_needflush_lock_map()), Tracked(&*lctx), needflush_perm).needflush;
        let cpu = self.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), cpu_lock_perm);
        if enabled { cpu.fp.reset_and_disable(cpu_id, Tracked(cpu_fp), Tracked(cpu_op), Tracked(&*lctx)); }
        cpu.cr3_pcid.write(cpu_id, default_cr3, KERNEL_DEFAULT_PCID, pending, tlb, Ghost(arbitrary()), Ghost(None), Tracked(&mut *lctx));
        cpu.current_prc = None;
        cpu.current_thrd = None;
        cpu.current_pt = None;
        cpu.state = CpuState::Idle;
        hw_cr3_pcid[cpu_id].store(cpu_id, default_cr3, KERNEL_DEFAULT_PCID, Tracked(&*lctx));
        let entry = needflush.borrow_mut_typed(cpu_id, KERNEL_DEFAULT_PCID, Ghost(lctx.pcid_needflush_lock_map()), Tracked(&*lctx), needflush_perm);
        entry.set(false);
        proof {
            assert(needflush.typed_lock_map_aligned(lctx.pcid_needflush_lock_map(), lctx.thread_id())) by { reveal(LockedArray2D::typed_lock_map_aligned); };
            block_current_eof(*old(self), *self, *old(needflush), *needflush, *old(hw_cr3_pcid), *hw_cr3_pcid, cpu_op.view(), cpu_id, default_cr3);
            let flushed = tlb.spec_index((cpu_id, KERNEL_DEFAULT_PCID));
            if pending { assert(flushed.tlb_4k =~= Map::empty() && flushed.tlb_2m =~= Map::empty() && flushed.tlb_1g =~= Map::empty()); }
        }
    }

    /// Force the remote cpu `cpu_id`, which this thread write-holds and marked for a kill in an earlier section, from running
    /// to idle: make it load the default page table with the default PCID, unmark it, and leave it idle. The IPI and the
    /// unmark come first in the section, in its Acquire phase. Its TLB entries, PCID flush flags, and dirty bitmap stay as
    /// they are. The running-to-idle IPI uses the target's kernel-call permission, which stays in the cpu object because the
    /// target is outside a kernel step while this thread holds its lock. The target's slot of `cpu_trap_frame` returns,
    /// holding the target's hardware registers if it was in user mode and its saved frame otherwise. The target resets its
    /// extended registers to their initial content and disables them.
    pub fn ipi_remote_running_to_idle(
        &mut self, cpu_id: CpuId, default_cr3: PageTableRoot, hw_cr3_pcid: &mut CpuHwCr3PcidArray, Tracked(cpu_op): Tracked<&mut CpuOpArray>,
        Tracked(lctx): Tracked<&mut LocalContext>, cpu_lock_perm: Tracked<&LockPerm>, Tracked(cpu_regs): Tracked<&CpuRegsArray>, Tracked(cpu_trap_frame): Tracked<&mut CpuTrapFrameTable>,
        Tracked(cpu_fp): Tracked<&mut CpuFpArray>,
    ) -> (ret: Tracked<TrapFramePerm>)
        requires
            old(self).inv(),
            old(self).spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id),
            old(self).spec_index(cpu_id).view().being_killed(),
            !(old(cpu_op).view()[cpu_id as int] is InStep),
            page_ptr_valid(default_cr3),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id != old(lctx).cpu_id(),
            old(lctx).lock_phase() is Acquire,
            old(self).typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(self).spec_index(cpu_id).view().is_init(),
            old(self).spec_index(cpu_id).view().view().wf(),
            old(self).spec_index(cpu_id).view().view().view().state is Running,
            old(self).spec_index(cpu_id).view().view().view().current_thrd is Some,
            old(cpu_trap_frame).view().dom().contains(cpu_id),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.view().token() == old(self).spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(hw_cr3_pcid)[cpu_id as int].owner_cpu() == cpu_id,
        ensures
            final(hw_cr3_pcid)[cpu_id as int].inv(),
            final(hw_cr3_pcid)[cpu_id as int].view() == (default_cr3, KERNEL_DEFAULT_PCID),
            final(hw_cr3_pcid)[cpu_id as int].owner_cpu() == old(hw_cr3_pcid)[cpu_id as int].owner_cpu(),
            forall|c: CpuId| #![trigger final(hw_cr3_pcid)[c as int]] #![trigger old(hw_cr3_pcid)[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id ==> final(hw_cr3_pcid)[c as int] == old(hw_cr3_pcid)[c as int],
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            old(lctx).cpu_lock_map().index(cpu_id).lock_id == old(self).spec_index(cpu_id).lock_id(),
            final(self).inv(),
            final(self).entries_unchanged_except(old(self), cpu_id),
            final(self).spec_index(cpu_id).view().is_init(),
            final(self).spec_index(cpu_id).view().view().wf(),
            final(self).spec_index(cpu_id).view().locking_thread() == old(self).spec_index(cpu_id).view().locking_thread(),
            !final(self).spec_index(cpu_id).view().being_killed(),
            final(self).spec_index(cpu_id).view().view_rodata() == old(self).spec_index(cpu_id).view().view_rodata(),
            final(self).spec_index(cpu_id).view().view_ghost() == old(self).spec_index(cpu_id).view().view_ghost(),
            final(self).typed_lock_map_aligned(old(lctx).cpu_lock_map().insert(cpu_id, TypedHeldLock { lock_id: final(self).spec_index(cpu_id).lock_id(), mode: TypedLockMode::Write }), final(lctx).thread_id()),
            final(self).spec_index(cpu_id).view().view().view() == (CpuView { state: CpuState::Idle, current_prc: None, current_thrd: None, current_pt: None, current_cr3: default_cr3, current_pcid: KERNEL_DEFAULT_PCID, fp_on: false, ..old(self).spec_index(cpu_id).view().view().view() }),
            final(self).spec_index(cpu_id).view().view().kernel_call_perm() == old(self).spec_index(cpu_id).view().view().kernel_call_perm(),
            final(cpu_fp).view() == old(cpu_fp).view().update(cpu_id as int, fp_init_state()),
            final(cpu_op).view() == old(cpu_op).view().update(cpu_id as int, CpuOpState::Idle),
            final(cpu_op).store_buffers() == old(cpu_op).store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
            final(cpu_op).interrupts() == old(cpu_op).interrupts(),
            final(cpu_op).halt_decided() == old(cpu_op).halt_decided(),
            final(cpu_trap_frame).view() == old(cpu_trap_frame).view().remove(cpu_id),
            ret.view().addr() == old(cpu_trap_frame).view()[cpu_id].addr(),
            ret.view().value() == if old(cpu_op).view()[cpu_id as int] is User { cpu_regs.view()[cpu_id as int] } else { old(cpu_trap_frame).view()[cpu_id].value() },
    {
        let ghost target_lock = self.spec_index(cpu_id).view();
        let cpu = self.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), cpu_lock_perm);
        let frame = hw_cr3_pcid[cpu_id].ipi_remote_running_to_idle_raw(&mut cpu.cr3_pcid, cpu_id, default_cr3, Tracked(&mut *cpu_op), Tracked(cpu.kernel_call_perm.borrow().tracked_borrow()),
            Ghost(target_lock), Tracked(&*lctx), Tracked(cpu_regs), Tracked(&mut *cpu_trap_frame), &mut cpu.fp, Tracked(&mut *cpu_fp));
        assert(self.spec_index(cpu_id).view().wlocked_by(&*lctx)) by { reveal(LockedArray::typed_lock_map_aligned); };
        self.unkill(cpu_id, Tracked(&*lctx));
        proof { lctx.enter_kernel_view_release(); }
        assert(self.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
        let cpu = self.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), cpu_lock_perm);
        cpu.current_prc = None;
        cpu.current_thrd = None;
        cpu.current_pt = None;
        cpu.state = CpuState::Idle;
        frame
    }

    /// Wake the remote cpu `cpu_id`, which this thread write-holds right after publishing it Idle from Off, out of
    /// `wait_until_online` with the wake-up IPI; the IPI uses the target's kernel-call permission in the cpu object.
    pub fn wake_remote(&self, cpu_id: CpuId, Tracked(cpu_op): Tracked<&mut CpuOpArray>, Tracked(lctx): Tracked<&LocalContext>, cpu_lock_perm: Tracked<&LockPerm>)
        requires
            self.inv(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id != lctx.cpu_id(),
            lctx.lock_phase() is Release,
            self.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
            typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
            self.spec_index(cpu_id).view().is_init(),
            self.spec_index(cpu_id).view().view().kernel_call_perm() == Some(cpu_id),
            self.spec_index(cpu_id).view().view().view().state is Idle,
            old(cpu_op).view()[cpu_id as int] is Off,
            cpu_present(cpu_id),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == lctx.thread_id(),
            cpu_lock_perm.view().token() == self.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        ensures
            final(cpu_op).view() == old(cpu_op).view().update(cpu_id as int, CpuOpState::Idle),
            final(cpu_op).store_buffers() == old(cpu_op).store_buffers(),
            final(cpu_op).interrupts() == old(cpu_op).interrupts().update(cpu_id as int, CpuInterruptState { pending: old(cpu_op).interrupts()[cpu_id as int].pending.insert(InterruptVector::Wake), ..old(cpu_op).interrupts()[cpu_id as int] }),
            final(cpu_op).halt_decided() == old(cpu_op).halt_decided(),
    {
        let cpu = self.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(lctx), cpu_lock_perm);
        ipi_wake(cpu_id, Tracked(&mut *cpu_op), Tracked(cpu.kernel_call_perm.borrow().tracked_borrow()), Tracked(lctx));
    }

    /// Select a thread on this running or idle CPU without changing containers.
    pub fn switch_to_thread(
        &mut self, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, cr3: PageTableRoot,
        pcid: Pcid, process_depth: usize, tlb: &mut CpuTLB, needflush: &mut PcidNeedFlushArray, hw_cr3_pcid: &mut CpuHwCr3PcidArray, Ghost(k): Ghost<KernelK>,
        needflush_perm: Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, cpu_lock_perm: Tracked<&LockPerm>,
    )
        requires
            old(self).inv(),
            old(tlb).inv(),
            page_ptr_valid(cr3),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(lctx).lock_phase() is Acquire,
            old(self).typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(self).spec_index(cpu_id).view().is_init(),
            old(self).spec_index(cpu_id).view().view().wf(),
            !(old(self).spec_index(cpu_id).view().view().view().state is Off),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.view().token() == old(self).spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            pcid_valid(pcid),
            pcid != KERNEL_DEFAULT_PCID,
            old(needflush).inv(),
            old(needflush).typed_lock_map_aligned(old(lctx).pcid_needflush_lock_map(), old(lctx).thread_id()),
            typed_lock_map_contains_mode(old(lctx).pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
            old(needflush).spec_index(cpu_id, pcid).inv(),
            needflush_perm.view().state() is WriteLock,
            needflush_perm.view().thread_id() == old(lctx).thread_id(),
            needflush_perm.view().token() == old(needflush).spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
            old(hw_cr3_pcid)[cpu_id as int].owner_cpu() == cpu_id,
            k.pt_mp.dom().contains(pagetable_ptr),
            k.pt_mp.spec_index(pagetable_ptr).view().higher.cr3 == cr3,
        ensures
            pcid_needflush_wf(*old(needflush)) ==> pcid_needflush_wf(*final(needflush)),
            final(needflush).inv(),
            cpu_hw_cr3_pcid_wf(*old(hw_cr3_pcid), *old(self), *old(needflush), k.cpu_op.view().view()) ==> cpu_hw_cr3_pcid_wf(*final(hw_cr3_pcid), *final(self), *final(needflush), k.cpu_op.view().view()),
            final(hw_cr3_pcid)[cpu_id as int].inv(),
            final(hw_cr3_pcid)[cpu_id as int].view() == (cr3, pcid),
            final(hw_cr3_pcid)[cpu_id as int].owner_cpu() == old(hw_cr3_pcid)[cpu_id as int].owner_cpu(),
            forall|c: CpuId| #![trigger final(hw_cr3_pcid)[c as int]] #![trigger old(hw_cr3_pcid)[c as int]] index_valid(NUM_CPUS, c) && c != cpu_id ==> final(hw_cr3_pcid)[c as int] == old(hw_cr3_pcid)[c as int],
            final(needflush).spec_index(cpu_id, pcid).view() == (PcidNeedFlush { needflush: false, ..old(needflush).spec_index(cpu_id, pcid).view() }),
            final(needflush).spec_index(cpu_id, pcid).view().index() == old(needflush).spec_index(cpu_id, pcid).view().index(),
            final(needflush).spec_index(cpu_id, pcid).is_init(),
            final(needflush).spec_index(cpu_id, pcid).locking_thread() == old(needflush).spec_index(cpu_id, pcid).locking_thread(),
            final(needflush).spec_index(cpu_id, pcid).view_ghost() == old(needflush).spec_index(cpu_id, pcid).view_ghost(),
            final(needflush).spec_index(cpu_id, pcid).view_rodata() == old(needflush).spec_index(cpu_id, pcid).view_rodata(),
            final(needflush).spec_index(cpu_id, pcid).being_killed() == old(needflush).spec_index(cpu_id, pcid).being_killed(),
            final(needflush).typed_lock_map_aligned(final(lctx).pcid_needflush_lock_map(), final(lctx).thread_id()),
            final(needflush).entries_unchanged_except(old(needflush), cpu_id, pcid),
            final(tlb).inv(),
            forall|other_cpu: CpuId, other_pcid: Pcid|
                #![trigger final(tlb).spec_index((other_cpu, other_pcid))]
                #![trigger old(tlb).spec_index((other_cpu, other_pcid))]
                #![trigger final(tlb).structure_cache((other_cpu, other_pcid))]
                #![trigger old(tlb).structure_cache((other_cpu, other_pcid))]
                index_valid(NUM_CPUS, other_cpu) && pcid_valid(other_pcid) && (other_cpu != cpu_id || other_pcid != pcid)
                    ==> final(tlb).spec_index((other_cpu, other_pcid)) == old(tlb).spec_index((other_cpu, other_pcid))
                    && final(tlb).structure_cache((other_cpu, other_pcid)) == old(tlb).structure_cache((other_cpu, other_pcid)),
            {
                let entry = old(self).spec_index(cpu_id).view().view().tlb_dirty_map().spec_index(pcid);
                let flush = old(needflush).spec_index(cpu_id, pcid).view().needflush || (entry is Some && (entry.unwrap().prc_ptr != prc_ptr || entry.unwrap().pt_ptr != pagetable_ptr));
                let table = whole_pagetable(k.pt_mp, k.pt_lower.view(), pagetable_ptr);
                &&& (!flush ==> *final(tlb) == *old(tlb))
                &&& final(tlb).view() == if flush { old(tlb).view().insert((cpu_id, pcid), final(tlb).spec_index((cpu_id, pcid))) } else { old(tlb).view() }
                &&& final(tlb).structure_caches() == if flush {
                    old(tlb).structure_caches().insert((cpu_id, pcid), final(tlb).structure_cache((cpu_id, pcid)))
                } else { old(tlb).structure_caches() }
                &&& flush ==> single_tlb_subset_of_present_pagetable(final(tlb).spec_index((cpu_id, pcid)), table)
                    && single_structure_cache_subset_of_present_pagetable(final(tlb).structure_cache((cpu_id, pcid)), table)
            },
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            old(lctx).cpu_lock_map().index(cpu_id).lock_id == old(self).spec_index(cpu_id).lock_id(),
            final(self).inv(),
            final(self).entries_unchanged_except(old(self), cpu_id),
            final(self).spec_index(cpu_id).view().is_init(),
            final(self).spec_index(cpu_id).view().view().wf(),
            final(self).spec_index(cpu_id).view().locking_thread() == old(self).spec_index(cpu_id).view().locking_thread(),
            final(self).spec_index(cpu_id).view().being_killed() == old(self).spec_index(cpu_id).view().being_killed(),
            final(self).spec_index(cpu_id).view().killer_info() == old(self).spec_index(cpu_id).view().killer_info(),
            final(self).spec_index(cpu_id).view().view_rodata() == old(self).spec_index(cpu_id).view().view_rodata(),
            final(self).spec_index(cpu_id).view().view_ghost() == old(self).spec_index(cpu_id).view().view_ghost(),
            final(self).typed_lock_map_aligned(old(lctx).cpu_lock_map().insert(cpu_id, TypedHeldLock { lock_id: final(self).spec_index(cpu_id).lock_id(), mode: TypedLockMode::Write }), final(lctx).thread_id()),
            final(self).spec_index(cpu_id).view().view().view() == (CpuView { state: CpuState::Running, current_prc: Some(prc_ptr), current_thrd: Some(thrd_ptr),
                current_pt: Some(pagetable_ptr), current_cr3: cr3, current_pcid: pcid, prc_depth: process_depth, tlb_dirty_map: final(self).spec_index(cpu_id).view().view().view().tlb_dirty_map,
                ..old(self).spec_index(cpu_id).view().view().view() }),
            final(self).spec_index(cpu_id).view().view().tlb_dirty_map() == old(self).spec_index(cpu_id).view().view().tlb_dirty_map().insert(pcid, Some(ProcessPageTablePair { prc_ptr, pt_ptr: pagetable_ptr })),
            final(self).spec_index(cpu_id).view().view().kernel_call_perm() == old(self).spec_index(cpu_id).view().view().kernel_call_perm(),
    {
        let pending = needflush.borrow_typed(cpu_id, pcid, Ghost(lctx.pcid_needflush_lock_map()), Tracked(&*lctx), needflush_perm).needflush;
        let cpu = self.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), cpu_lock_perm);
        let dirty = cpu.tlb_dirty_map.index(pcid);
        let flush = pending || match dirty {
            Some(entry) => entry.prc_ptr != prc_ptr || entry.pt_ptr != pagetable_ptr,
            None => false,
        };
        cpu.cr3_pcid.write(cpu_id, cr3, pcid, flush, tlb, Ghost(k), Ghost(Some(pagetable_ptr)), Tracked(&mut *lctx));
        cpu.state = CpuState::Running;
        cpu.current_prc = Some(prc_ptr);
        cpu.current_thrd = Some(thrd_ptr);
        cpu.current_pt = Some(pagetable_ptr);
        cpu.prc_depth = process_depth;
        cpu.tlb_dirty_map.update(pcid, Some(ProcessPageTablePair { prc_ptr, pt_ptr: pagetable_ptr }));
        hw_cr3_pcid[cpu_id].store(cpu_id, cr3, pcid, Tracked(&*lctx));
        let entry = needflush.borrow_mut_typed(cpu_id, pcid, Ghost(lctx.pcid_needflush_lock_map()), Tracked(&*lctx), needflush_perm);
        entry.set(false);
        proof {
            assert(needflush.typed_lock_map_aligned(lctx.pcid_needflush_lock_map(), lctx.thread_id())) by { reveal(LockedArray2D::typed_lock_map_aligned); };
            switch_to_thread_eof(*old(self), *self, *old(needflush), *needflush, *old(hw_cr3_pcid), *hw_cr3_pcid, k.cpu_op.view().view(), cpu_id, cr3, pcid);
        }
    }

    /// Run `thrd_ptr`, a thread of the process this running CPU already runs: only the current thread changes. The page
    /// table, CR3, PCID, depth, dirty bitmap, the PCID's flush flag, and the published hardware cr3/pcid word stay as they
    /// are, so no TLB entry is flushed.
    pub fn switch_to_thread_same_process(&mut self, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>, cpu_lock_perm: Tracked<&LockPerm>)
        requires
            old(self).inv(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(lctx).lock_phase() is Acquire,
            old(self).typed_lock_map_aligned(old(lctx).cpu_lock_map(), old(lctx).thread_id()),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(self).spec_index(cpu_id).view().is_init(),
            old(self).spec_index(cpu_id).view().view().wf(),
            old(self).spec_index(cpu_id).view().view().view().state is Running,
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.view().token() == old(self).spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_unchanged(old(lctx), final(lctx)),
            old(lctx).cpu_lock_map().index(cpu_id).lock_id == old(self).spec_index(cpu_id).lock_id(),
            final(self).inv(),
            final(self).entries_unchanged_except(old(self), cpu_id),
            final(self).spec_index(cpu_id).view().is_init(),
            final(self).spec_index(cpu_id).view().view().wf(),
            final(self).spec_index(cpu_id).view().locking_thread() == old(self).spec_index(cpu_id).view().locking_thread(),
            final(self).spec_index(cpu_id).view().being_killed() == old(self).spec_index(cpu_id).view().being_killed(),
            final(self).spec_index(cpu_id).view().killer_info() == old(self).spec_index(cpu_id).view().killer_info(),
            final(self).spec_index(cpu_id).view().view_rodata() == old(self).spec_index(cpu_id).view().view_rodata(),
            final(self).spec_index(cpu_id).view().view_ghost() == old(self).spec_index(cpu_id).view().view_ghost(),
            final(self).typed_lock_map_aligned(old(lctx).cpu_lock_map().insert(cpu_id, TypedHeldLock { lock_id: final(self).spec_index(cpu_id).lock_id(), mode: TypedLockMode::Write }), final(lctx).thread_id()),
            final(self).spec_index(cpu_id).view().view().view() == (CpuView { current_thrd: Some(thrd_ptr), ..old(self).spec_index(cpu_id).view().view().view() }),
            final(self).spec_index(cpu_id).view().view().kernel_call_perm() == old(self).spec_index(cpu_id).view().view().kernel_call_perm(),
    {
        proof { lctx.enter_kernel_view_release(); }
        let cpu = self.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), cpu_lock_perm);
        cpu.current_thrd = Some(thrd_ptr);
    }

    /// Saves the extended registers of the own cpu `cpu_id` into the FP save area of its leaving thread `thread`, at `thrd_ptr`, when that thread
    /// uses them (they are then enabled); returns whether it does. A thread that does not use them pays only the test.
    #[inline(always)]
    pub fn fp_save_own(&self, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, thread: &mut Thread, Tracked(cpu_fp): Tracked<&CpuFpArray>, Tracked(cpu_op): Tracked<&CpuOpArray>,
        Tracked(lctx): Tracked<&LocalContext>, cpu_lock_perm: Tracked<&LockPerm>) -> (ret: bool)
        requires
            self.inv(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == lctx.cpu_id(),
            cpu_op.view().spec_index(cpu_id as int) is InStep,
            self.typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
            typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
            self.spec_index(cpu_id).view().is_init(),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == lctx.thread_id(),
            cpu_lock_perm.view().token() == self.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(thread).inv(),
            old(thread).uses_fp ==> {
                &&& self.spec_index(cpu_id).view().view().view().fp_on
                &&& fp_state_wf(cpu_fp.view().spec_index(cpu_id as int))
                &&& page_ptr_valid(thrd_ptr)
                &&& old(thread).fp_area.addr() == thread_fp_area_addr(thrd_ptr)
            },
        ensures
            ret == old(thread).uses_fp,
            final(thread).inv(),
            *final(thread) == (Thread { fp_area: final(thread).fp_area, ..*old(thread) }),
            final(thread).fp_area.addr() == old(thread).fp_area.addr(),
            ret ==> final(thread).fp_area.valid() && final(thread).fp_area.view() == cpu_fp.view().spec_index(cpu_id as int),
            !ret ==> *final(thread) == *old(thread),
    {
        let uses_fp = thread.uses_fp;
        if uses_fp {
            let area_addr = thread_fp_area_addr_exec(thrd_ptr);
            let cpu = self.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(lctx), cpu_lock_perm);
            cpu.fp.save(cpu_id, area_addr, &mut thread.fp_area, Tracked(cpu_fp), Tracked(cpu_op), Tracked(lctx));
        }
        uses_fp
    }

    /// Hands the extended registers of the own cpu `cpu_id`, enabled exactly when `enabled` (its leaving thread, if any, used them and saved
    /// them), to its entering thread `thrd_ptr`: when that thread uses them (`uses_fp`), enables them unless they are enabled and restores its
    /// FP save area `area`; otherwise, when they are enabled, resets and disables them, so nothing of the leaving thread stays on the cpu.
    /// Two threads that do not use them pay only the tests.
    #[inline(always)]
    pub fn fp_switch_own(&mut self, cpu_id: CpuId, enabled: bool, uses_fp: bool, thrd_ptr: RwLockThreadPtr, area: &FpAreaSlot, Tracked(cpu_fp): Tracked<&mut CpuFpArray>,
        Tracked(cpu_op): Tracked<&CpuOpArray>, Tracked(lctx): Tracked<&LocalContext>, cpu_lock_perm: Tracked<&LockPerm>)
        requires
            old(self).inv(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == lctx.cpu_id(),
            cpu_op.view().spec_index(cpu_id as int) is InStep,
            old(self).typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
            typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(self).spec_index(cpu_id).view().is_init(),
            old(self).spec_index(cpu_id).view().view().wf(),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == lctx.thread_id(),
            cpu_lock_perm.view().token() == old(self).spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(self).spec_index(cpu_id).view().view().view().fp_on == enabled,
            uses_fp ==> area.valid() && page_ptr_valid(thrd_ptr) && area.addr() == thread_fp_area_addr(thrd_ptr),
            uses_fp ==> old(self).spec_index(cpu_id).view().view().view().current_thrd is Some,
        ensures
            final(self).inv(),
            final(self).entries_unchanged_except(old(self), cpu_id),
            final(self).typed_lock_map_aligned(lctx.cpu_lock_map(), lctx.thread_id()),
            final(self).spec_index(cpu_id).view().is_init(),
            final(self).spec_index(cpu_id).view().view().wf(),
            final(self).spec_index(cpu_id).view().locking_thread() == old(self).spec_index(cpu_id).view().locking_thread(),
            final(self).spec_index(cpu_id).view().being_killed() == old(self).spec_index(cpu_id).view().being_killed(),
            final(self).spec_index(cpu_id).view().killer_info() == old(self).spec_index(cpu_id).view().killer_info(),
            final(self).spec_index(cpu_id).view().view_rodata() == old(self).spec_index(cpu_id).view().view_rodata(),
            final(self).spec_index(cpu_id).view().view_ghost() == old(self).spec_index(cpu_id).view().view_ghost(),
            final(self).spec_index(cpu_id).view().view().view() == (CpuView { fp_on: uses_fp, ..old(self).spec_index(cpu_id).view().view().view() }),
            final(self).spec_index(cpu_id).view().view().kernel_call_perm() == old(self).spec_index(cpu_id).view().view().kernel_call_perm(),
            final(cpu_fp).view() == if uses_fp { old(cpu_fp).view().update(cpu_id as int, area.view()) } else if enabled {
                old(cpu_fp).view().update(cpu_id as int, fp_init_state())
            } else { old(cpu_fp).view() },
    {
        if uses_fp {
            let area_addr = thread_fp_area_addr_exec(thrd_ptr);
            let cpu = self.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(lctx), cpu_lock_perm);
            if !enabled { cpu.fp.enable(cpu_id, Tracked(cpu_op), Tracked(lctx)); }
            cpu.fp.restore(cpu_id, area_addr, area, Tracked(cpu_fp), Tracked(cpu_op), Tracked(lctx));
        } else if enabled {
            let cpu = self.borrow_mut_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(lctx), cpu_lock_perm);
            cpu.fp.reset_and_disable(cpu_id, Tracked(cpu_fp), Tracked(cpu_op), Tracked(lctx));
        }
    }
}

impl LockInvTrait for Cpu {
    /// Same as `wf`.
    open spec fn inv(&self) -> bool { self.wf() }
}

impl LockMajorTrait for Cpu {
    open spec fn lock_major_1(&self) -> LockMajorId { CPU_LOCK_MAJOR_RUNNING }
    open spec fn lock_major_2(&self) -> LockMajorId { CPU_LOCK_MAJOR_IDLE }
    open spec fn lock_major_3(&self) -> LockMajorId { CPU_LOCK_MAJOR_OFF }
    open spec fn lock_major_default(&self) -> LockMajorId { PAGE_TABLE_LOCK_MAJOR }
    open spec fn lock_major_1_predicate(&self) -> bool { self.view().state is Running }
    open spec fn lock_major_2_predicate(&self) -> bool { self.view().state is Idle }
    open spec fn lock_major_3_predicate(&self) -> bool { self.view().state is Off }
    open spec fn lock_major_default_predicate(&self) -> bool { true }
}

impl LockOwnerIdTrait for Cpu {
    open spec fn container_depth(&self) -> LockOwnerId {
        if self.view().state is Off { LockOwnerId::None } else { LockOwnerId::Some(self.view().ctn_depth) }
    }

    open spec fn process_depth(&self) -> LockOwnerId {
        if self.view().current_prc is Some { LockOwnerId::Some(self.view().prc_depth) } else { LockOwnerId::None }
    }
}
}
