use vstd::prelude::*;
use crate::*;
use super::syscall_pci_bar_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_pci_bar_map_4k_trace::*;
#[cfg(feature = "split-crates")]
use veriflat_map_4k::map_4k::{mmap_4k_build_structure::MissingPageTableLevel, mmap_4k_install_one::install_one_mmap_4k_directory_page};
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::map_4k::{mmap_4k_build_structure::MissingPageTableLevel, mmap_4k_install_one::install_one_mmap_4k_directory_page};
#[cfg(all(verus_keep_ghost, feature = "split-crates"))]
use veriflat_map_4k::map_4k::mmap_4k_build_structure_spec::{map_4k_directory_rank, map_4k_installed_directory};
#[cfg(all(verus_keep_ghost, not(feature = "split-crates")))]
use crate::kernel::implementation::map_4k::mmap_4k_build_structure_spec::{map_4k_directory_rank, map_4k_installed_directory};

verus! {
/// With cpu `cpu_id`, its running thread, and the pagetable `pagetable` of the thread's process write-held while the thread maps
/// `va`: unless the entry of `level` on the walk of `va` is `present`, installs it with one directory step funded by the thread.
/// The window of `va` is held through `held_window` exactly while its L3 entry resolves; installing the L3 entry takes it.
pub(super) fn map_pci_bar_4k_install_directory(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, level: MissingPageTableLevel, present: bool,
    cpu_id: CpuId, slot: usize, page_index: usize, va: VAddr, indices: (L4Index, L3Index, L2Index, L1Index), alloc_ptr_4k: RwLockPageAllocatorPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pagetable: RwLockPageTableRoot, Tracked(thread_perm): Tracked<&LockPerm>,
    Tracked(pagetable_perm): Tracked<&LockPerm>, Tracked(held_window): Tracked<Option<LockPerm>>,
) -> (ret: Tracked<Option<LockPerm>>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        old(steps).snapshot_k() == *old(krnl),
        map_pci_bar_4k_trace_after_directories(old(steps).view(), cpu_id, slot, page_index, va),
        old(steps).view().len() <= map_4k_directory_rank(map_4k_installed_directory(level)),
        va_4k_valid(va),
        indices == spec_va2index(va),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        !(old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie),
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
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is Some,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0 is MapPciBar4k,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->MapPciBar4k_va == va,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k + map_4k_directory_rank(old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->MapPciBar4k_directory) >= 4,
        map_4k_directory_rank(old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->MapPciBar4k_directory) < map_4k_directory_rank(map_4k_installed_directory(level)),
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
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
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
            &&& present == match level {
                MissingPageTableLevel::L4 => t.spec_resolve_mapping_l4(indices.0) is Some,
                MissingPageTableLevel::L3 => t.spec_resolve_mapping_l3(indices.0, indices.1) is Some,
                MissingPageTableLevel::L2 => t.spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
            }
            &&& level is L3 ==> t.spec_resolve_mapping_l4(indices.0) is Some
            &&& level is L2 ==> t.spec_resolve_mapping_l3(indices.0, indices.1) is Some
        }),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        final(steps).snapshot_k() == *final(krnl),
        map_pci_bar_4k_trace_after_directories(final(steps).view(), cpu_id, slot, page_index, va),
        final(steps).view().len() <= old(steps).view().len() + 1,
        final(steps).view()[0] == old(steps).view()[0],
        nonwindow_typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(krnl).pci_bars == old(krnl).pci_bars,
        final(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        final(krnl).prc_mp.dom().contains(prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable,
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        !(final(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(final(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        thread_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        !final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is Some,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0 is MapPciBar4k,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->MapPciBar4k_va == va,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k
            + map_4k_directory_rank(final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->MapPciBar4k_directory) >= 4,
        map_4k_directory_rank(final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->MapPciBar4k_directory) <= map_4k_directory_rank(map_4k_installed_directory(level)),
        final(krnl).pt_mp.dom().contains(pagetable),
        pagetable_perm.token() == final(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.pci == old(krnl).pt_mp.spec_index(pagetable).view().higher.pci,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).leaves_present(),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == pagetable && w == window_of(va) && ret.view() is Some),
        !(level is L3) ==> ret.view() == held_window,
        ({
            let t = whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable);
            let t0 = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable);
            let window = ret.view()->Some_0;
            &&& !t.mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
            &&& !t.mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
            &&& !t.mapping_4k().dom().contains(va)
            &&& (ret.view() is Some) == (t.spec_resolve_mapping_l3(indices.0, indices.1) is Some)
            &&& ret.view() is Some ==> typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (pagetable, window_of(va)), TypedLockMode::Write)
            &&& ret.view() is Some ==> window.state() is WriteLock && window.thread_id() == final(lctx).thread_id()
            &&& ret.view() is Some
                ==> t.lower.l2_locking_thread(t.window_l2_page(indices.0, indices.1), indices.2) == (RwLockState::Write { thrd_id: window.thread_id(), lock_id: window.token() })
            &&& ret.view() is Some ==> !t.lower.l2_entry_hides_l1(t.window_l2_page(indices.0, indices.1), indices.2)
            &&& match level {
                MissingPageTableLevel::L4 => t.spec_resolve_mapping_l4(indices.0) is Some,
                MissingPageTableLevel::L3 => t.spec_resolve_mapping_l3(indices.0, indices.1) is Some,
                MissingPageTableLevel::L2 => t.spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
            }
            &&& level is L4 ==> (t.spec_resolve_mapping_l3(indices.0, indices.1) is Some) == (t0.spec_resolve_mapping_l3(indices.0, indices.1) is Some)
            &&& !(level is L2) ==> (t.spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some) == (t0.spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some)
        }),
{
    hide(Set::is_empty);
    assert(!old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); };
    let tracked mut window = held_window;
    if !present {
        let ghost before = steps.view();
        proof {
            spec_va_4k_index_roundtrip_at(va, indices.0, indices.1, indices.2, indices.3);
            spec_va_4k_index_roundtrip_at(window_of(va).va, indices.0, indices.1, indices.2, 0usize);
            kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl);
            container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
            pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
            if level is L3 { whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).higher.wf_mapping_1g_at(indices.0, indices.1); }
            if level is L2 { whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).wf_mapping_2m_at(indices.0, indices.1, indices.2); }
            let (l4i, l3i, l2i) = (indices.0, indices.1, indices.2);
            assert(va_2m_valid(spec_index2va((l4i, l3i, l2i, 0usize)))) by (bit_vector) requires KERNEL_MEM_END_L4INDEX <= l4i < 512, l3i < 512, l2i < 512;
        }
        let tracked held = if level is L2 { Some(window.tracked_borrow()) } else { None };
        let Tracked(minted) = install_one_mmap_4k_directory_page(krnl, level, alloc_ptr_4k, thrd_ptr, prc_ptr, ctn_ptr, cpu_id, pagetable, (indices.0, indices.1, indices.2),
            indices.2, indices.2, true, None, thrd_ptr, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_perm), Tracked(thread_perm), Tracked(pagetable_perm), Tracked(None),
            Tracked(None), Tracked(held));
        proof {
            broadcast use spec_va_2m_valid_index_roundtrip;
            map_pci_bar_4k_trace_directory_step(&*steps, before, cpu_id, slot, page_index, va);
            if level is L3 {
                let tracked mut minted = minted;
                window = Some(minted.tracked_remove(indices.2));
            }
        }
    }
    Tracked(window)
}
} // verus!
