use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;
use super::syscall_pci_bar_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_pci_bar_map_4k_trace::*;
use super::syscall_pci_bar_map_4k_exit::map_pci_bar_4k_install_and_exit;
use super::syscall_pci_bar_map_4k_directory::map_pci_bar_4k_install_directory;
#[cfg(feature = "split-crates")]
use veriflat_map_4k::map_4k::mmap_4k_build_structure::MissingPageTableLevel;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::map_4k::mmap_4k_build_structure::MissingPageTableLevel;

verus! {
/// With cpu `cpu_id`, its running thread, and the pagetable `pagetable` of the thread's process write-held since the entry snapshot
/// `entry_lctx` was aligned with, `va` uncovered, the slot's page `addr` of the function of the array entry `index`, and mmap's quota:
/// records the enter step, installs the missing L4, L3, and L2 directories with one step each, installs the IO leaf in the window of
/// `va`, releases every lock, and records the exit step.
pub(super) fn map_pci_bar_4k_map_and_finish(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, slot: usize, page_index: usize, va: VAddr,
    addr: PAddr, index: usize, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot,
    Ghost(entry_lctx): Ghost<LocalContext>, Tracked(cpu_perm): Tracked<LockPerm>, Tracked(thread_perm): Tracked<LockPerm>, Tracked(pagetable_perm): Tracked<LockPerm>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).view().len() == 0,
        old(steps).snapshot_k().inv(),
        typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
        va_4k_valid(va),
        ({
            let s = old(steps).snapshot_k();
            let cpu = s.cpu_arr.spec_index(cpu_id).view();
            let thread = s.thrd_mp.spec_index(thrd_ptr);
            let table = whole_pagetable(s.pt_mp, s.pt_lower.view(), pagetable);
            let idx = spec_va2index(va);
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().current_thrd == Some(thrd_ptr)
            &&& cpu.view().view().current_prc == Some(prc_ptr)
            &&& s.thrd_mp.dom().contains(thrd_ptr)
            &&& !thread.being_killed()
            &&& thread.view().owning_prc == prc_ptr
            &&& thread.view().state == (ThreadState::RUNNING { cpu_id })
            &&& s.ctn_mp.dom().contains(thread.view().owning_ctn)
            &&& s.prc_mp.dom().contains(prc_ptr)
            &&& !s.prc_mp.spec_index(prc_ptr).view().zombie
            &&& s.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable
            &&& s.pt_mp.dom().contains(pagetable)
            &&& table.leaves_present()
            &&& slot < s.pci_bars.view().len() && s.pci_bars.view()[slot as int].spec_page_4k(page_index) is Some
            &&& table.higher.pci.view().dom().contains(s.pci_bars.view()[slot as int].bdf)
            &&& !table.mapping_1g().dom().contains(spec_index2va((idx.0, idx.1, 0, 0)))
            &&& !table.mapping_2m().dom().contains(spec_index2va((idx.0, idx.1, idx.2, 0)))
            &&& !table.mapping_4k().dom().contains(va)
            &&& thread.view().quota_4k >= 4
        }),
        slot < old(krnl).pci_bars.view().len(),
        old(krnl).pci_bars.view()[slot as int].spec_page_4k(page_index) == Some(addr),
        pci_bar_function_of_page(old(krnl).pci_bars.view(), addr) == Some(old(krnl).pci_bars.view()[slot as int].bdf),
        io_page_range_valid(addr, PAGE_SZ_4K),
        index < PCI_FUNCTIONS_PER_PROCESS,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.spec_entry(index as int).used,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.spec_entry(index as int).bdf == old(krnl).pci_bars.view()[slot as int].bdf,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 4,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        ({
            let table = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable);
            let idx = spec_va2index(va);
            &&& !table.mapping_1g().dom().contains(spec_index2va((idx.0, idx.1, 0, 0)))
            &&& !table.mapping_2m().dom().contains(spec_index2va((idx.0, idx.1, idx.2, 0)))
            &&& !table.mapping_4k().dom().contains(va)
        }),
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, pt_mp: old(krnl).pt_mp, ..old(steps).snapshot_k() }),
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        old(krnl).pt_mp.unchanged_except(&old(steps).snapshot_k().pt_mp, pagetable),
        ({
            let pre = old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view();
            let post = old(krnl).cpu_arr.spec_index(cpu_id).view();
            &&& !pre.locked()
            &&& post.locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_perm.token() })
            &&& post.view().view() == pre.view().view()
            &&& post.view().kernel_call_perm() is None
            &&& post.being_killed() == pre.being_killed()
            &&& post.killer_info() == pre.killer_info()
            &&& cpu_perm.state() is WriteLock
            &&& cpu_perm.thread_id() == old(lctx).thread_id()
        }),
        wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), old(krnl).thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_perm),
        !old(steps).snapshot_k().pt_mp.spec_index(pagetable).locked(),
        old(krnl).pt_mp.spec_index(pagetable).locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: pagetable_perm.token() }),
        old(krnl).pt_mp.spec_index(pagetable).view().higher == old(steps).snapshot_k().pt_mp.spec_index(pagetable).view().higher,
        old(krnl).pt_mp.spec_index(pagetable).being_killed() == old(steps).snapshot_k().pt_mp.spec_index(pagetable).being_killed(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).leaves_present(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.all_windows_unlocked(),
        !(old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie)
            ==> old(krnl).pt_mp.spec_index(pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        pagetable_perm.state() is WriteLock,
        pagetable_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).ctn_mp.dom().contains(old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).pt_mp.dom().contains(pagetable),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).pagetable_lock_map().dom() =~= set![pagetable],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        map_pci_bar_4k_syscall_trace(final(steps).view(), cpu_id, slot, page_index, va),
{
    hide(Set::is_empty);
    let ghost entry = old(steps).snapshot_k();
    assert(!(krnl.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(krnl.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie)) by {
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_objects_wf_at(krnl.prc_mp, prc_ptr); process_emptied_threads_wf_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr);
    };
    let indices = va2index(va);
    proof {
        spec_va_4k_index_roundtrip_at(va, indices.0, indices.1, indices.2, indices.3);
        spec_va_4k_index_roundtrip_at(window_of(va).va, indices.0, indices.1, indices.2, 0usize);
        pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).higher.wf_mapping_1g_at(indices.0, indices.1);
        container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
        let (l4i, l3i, l2i) = (indices.0, indices.1, indices.2);
        assert(va_2m_valid(spec_index2va((l4i, l3i, l2i, 0usize)))) by (bit_vector) requires KERNEL_MEM_END_L4INDEX <= l4i < 512, l3i < 512, l2i < 512;
    }
    let alloc_ptr_4k = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().allc_ptr_4k;
    let (l4_present, l3_present, l2_present) = {
        let pt = krnl.pt_mp.borrow_typed(pagetable, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(&pagetable_perm));
        let tracked lower = krnl.pt_lower.borrow().tracked_borrow(pagetable);
        match pt.higher.get_entry_l4(indices.0) {
            None => (false, false, false),
            Some(l4) => match pt.higher.get_entry_l3(indices.0, indices.1, &l4) {
                None => (true, false, false),
                Some(l3) => (true, true, pt.higher.get_entry_l2(Tracked(lower), Ghost(pagetable), Tracked(&*lctx), indices.0, indices.1, indices.2, &l3).is_some()),
            },
        }
    };
    // enter step: the three locks taken since the entry, the window of `va` when it exists, and the progress of mapping `va`
    let tracked mut held_window: Option<LockPerm> = None;
    if l3_present {
        proof { krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable); }
        let Tracked(w) = krnl.lock_pagetable_window::<true>(pagetable, indices.0, indices.1, indices.2, Tracked(&pagetable_perm), Tracked(&mut *lctx));
        proof { held_window = Some(w); }
    }
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::MapPciBar4k { va, directory: Map4kDirectory::None })), Tracked(&*lctx), Tracked(&thread_perm));
    proof {
        let entered = *krnl;
        let c = whole_pagetable(entry.pt_mp, entry.pt_lower.view(), pagetable);
        assert_maps_equal!(entered.pt_lower.view(), entry.pt_lower.view().insert(pagetable, entered.pt_lower.view().spec_index(pagetable)));
        if !l3_present && c.lower.pt_window_locks.dom().contains(window_of(va)) { pagetable_lower_wf_at(entry.pt_mp, entry.pt_lower.view(), pagetable); c.wf_window_locks_va_at(window_of(va)); }
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        process_cpu_wf_at(entry.prc_mp, entry.cpu_arr, cpu_id); process_thread_wf_thread_at(entry.prc_mp, entry.thrd_mp, thrd_ptr);
        kernel_cpu_thread_pagetable_window_lock_states_and_progress_changed_implies_u_step(&entry, &entered, &entry_lctx, cpu_id, thrd_ptr, prc_ptr, pagetable);
        map_pci_bar_4k_enter_step_from_k(&entry, kernel_k_to_kernel_u(entered), whole_pagetable(entered.pt_mp, entered.pt_lower.view(), pagetable).lower.pt_window_locks, cpu_id, prc_ptr,
            thrd_ptr, pagetable, slot, page_index, va);
        map_pci_bar_4k_trace_enter_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(entry), kernel_k_to_kernel_u(entered), cpu_id, slot, page_index, va);
    }
    map_pci_bar_4k_install_directories_and_exit(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, slot, page_index, va, addr, index, indices, alloc_ptr_4k, prc_ptr,
        thrd_ptr, ctn_ptr, pagetable, l4_present, l3_present, l2_present, Ghost(entry), Tracked(cpu_perm), Tracked(thread_perm), Tracked(pagetable_perm), Tracked(held_window));
}

/// With the enter step of mapping `va` recorded, cpu `cpu_id`, its running thread, and the pagetable `pagetable` of the thread's process
/// write-held, the window of `va` held through `held_window` exactly while its L3 entry resolves, and `l4_present`, `l3_present`, and
/// `l2_present` telling which entries on the walk of `va` resolve: installs the missing L4, L3, and L2 directories with one step each,
/// installs the IO leaf mapping the slot's page `addr` for the function of the array entry `index`, releases every lock, and records the
/// exit step that completes the trace started at the projection of `entry`.
#[inline(always)]
fn map_pci_bar_4k_install_directories_and_exit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, slot: usize, page_index: usize, va: VAddr,
    addr: PAddr, index: usize, indices: (L4Index, L3Index, L2Index, L1Index), alloc_ptr_4k: RwLockPageAllocatorPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot, l4_present: bool, l3_present: bool, l2_present: bool, Ghost(entry): Ghost<KernelK>,
    Tracked(cpu_perm): Tracked<LockPerm>, Tracked(thread_perm): Tracked<LockPerm>, Tracked(pagetable_perm): Tracked<LockPerm>, Tracked(held_window): Tracked<Option<LockPerm>>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        old(steps).snapshot_k() == *old(krnl),
        map_pci_bar_4k_trace_after_directories(old(steps).view(), cpu_id, slot, page_index, va),
        old(steps).view().len() == 1,
        old(steps).view()[0].old_u == kernel_k_to_kernel_u(entry),
        entry.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        entry.thrd_mp.dom().contains(thrd_ptr),
        entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        slot < entry.pci_bars.view().len(),
        entry.pci_bars.view()[slot as int].spec_page_4k(page_index) == Some(addr),
        old(krnl).pci_bars == entry.pci_bars,
        va_4k_valid(va),
        indices == spec_va2index(va),
        pci_bar_function_of_page(old(krnl).pci_bars.view(), addr) == Some(entry.pci_bars.view()[slot as int].bdf),
        io_page_range_valid(addr, PAGE_SZ_4K),
        index < PCI_FUNCTIONS_PER_PROCESS,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.spec_entry(index as int).used,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pci.spec_entry(index as int).bdf == entry.pci_bars.view()[slot as int].bdf,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_perm.state() is WriteLock,
        cpu_perm.thread_id() == old(lctx).thread_id(),
        cpu_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_perm.state() is WriteLock,
        thread_perm.thread_id() == old(lctx).thread_id(),
        thread_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::MapPciBar4k { va, directory: Map4kDirectory::None }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 4,
        old(krnl).pt_mp.dom().contains(pagetable),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pagetable_perm.state() is WriteLock,
        pagetable_perm.thread_id() == old(lctx).thread_id(),
        pagetable_perm.token() == old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).leaves_present(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).pagetable_lock_map().dom() =~= set![pagetable],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == pagetable && w == window_of(va) && held_window is Some),
        ({
            let t = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable);
            let window = held_window->Some_0;
            &&& !t.mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
            &&& !t.mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
            &&& !t.mapping_4k().dom().contains(va)
            &&& (held_window is Some) == (t.spec_resolve_mapping_l3(indices.0, indices.1) is Some)
            &&& held_window is Some ==> typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (pagetable, window_of(va)), TypedLockMode::Write)
            &&& held_window is Some ==> window.state() is WriteLock && window.thread_id() == old(lctx).thread_id()
            &&& held_window is Some
                ==> t.lower.l2_locking_thread(t.window_l2_page(indices.0, indices.1), indices.2) == (RwLockState::Write { thrd_id: window.thread_id(), lock_id: window.token() })
            &&& held_window is Some ==> !t.lower.l2_entry_hides_l1(t.window_l2_page(indices.0, indices.1), indices.2)
            &&& l4_present == (t.spec_resolve_mapping_l4(indices.0) is Some)
            &&& l3_present == (t.spec_resolve_mapping_l3(indices.0, indices.1) is Some)
            &&& l2_present == (t.spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some)
        }),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        map_pci_bar_4k_syscall_trace(final(steps).view(), cpu_id, slot, page_index, va),
{
    // directory steps: the missing L4, L3, and L2 entries, in increasing rank
    proof { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_objects_wf_at(krnl.prc_mp, prc_ptr); process_emptied_threads_wf_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr); }
    let Tracked(held_window) = map_pci_bar_4k_install_directory(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), MissingPageTableLevel::L4, l4_present, cpu_id, slot, page_index, va, indices,
        alloc_ptr_4k, prc_ptr, thrd_ptr, ctn_ptr, pagetable, Tracked(&thread_perm), Tracked(&pagetable_perm), Tracked(held_window));
    let Tracked(held_window) = map_pci_bar_4k_install_directory(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), MissingPageTableLevel::L3, l3_present, cpu_id, slot, page_index, va, indices,
        alloc_ptr_4k, prc_ptr, thrd_ptr, ctn_ptr, pagetable, Tracked(&thread_perm), Tracked(&pagetable_perm), Tracked(held_window));
    let Tracked(held_window) = map_pci_bar_4k_install_directory(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), MissingPageTableLevel::L2, l2_present, cpu_id, slot, page_index, va, indices,
        alloc_ptr_4k, prc_ptr, thrd_ptr, ctn_ptr, pagetable, Tracked(&thread_perm), Tracked(&pagetable_perm), Tracked(held_window));
    let tracked window_perm = held_window.tracked_unwrap();
    proof {
        broadcast use spec_va_2m_valid_index_roundtrip;
        process_objects_wf_at(krnl.prc_mp, prc_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
    }
    map_pci_bar_4k_install_and_exit(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, slot, page_index, va, addr, index, prc_ptr, thrd_ptr, ctn_ptr, pagetable, Ghost(entry),
        Tracked(cpu_perm), Tracked(thread_perm), Tracked(pagetable_perm), Tracked(window_perm));
}
} // verus!
