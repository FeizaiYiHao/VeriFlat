// Module group: `syscall_mmap_1g_map_one_leaf`, `syscall_mmap_1g_map_range`, `syscall_mmap_1g_precheck`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_sets_equal, assert_sets_equal_internal};
use super::syscall_mmap_1g_map_owned::map_owned_1g_page;
#[cfg(verus_keep_ghost)]
use super::syscall_mmap_1g_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_mmap_1g_map_trace::{mmap_1g_leaf_step_from_k, mmap_1g_middle_steps_from_directory, mmap_1g_middle_steps_from_leaf};
#[cfg(feature = "split-crates")]
use veriflat_alloc_page::allocate_free_1g_page::allocate_free_1g_page::allocate_free_1g_page;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::allocate_free_1g_page::allocate_free_1g_page::allocate_free_1g_page;
#[cfg(feature = "split-crates")]
use veriflat_map_4k::map_4k::mmap_1g_install_directory::install_one_mmap_1g_directory_page;
#[cfg(not(feature = "split-crates"))]
use crate::kernel::implementation::map_4k::mmap_1g_install_directory::install_one_mmap_1g_directory_page;

// ---- syscall_mmap_1g_map_one_leaf.rs ----
verus! {
/// Map `va`, page `mapped` of `range`, under the big write lock of `pagetable`, whose L3 entry for `va` links no L2 page and holds no leaf below a present L4 entry: allocate a 1G page and publish its present, writable, executable leaf as one leaf step. Only the 1G leaf of `va` changes
/// in the table.
pub(super) fn mmap_1g_map_one_leaf(
    krnl: &mut KernelK, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId, pagetable: RwLockPageTableRoot, va: VAddr,
    Ghost(range): Ghost<VaRange1g>, Ghost(mapped): Ghost<usize>, Ghost(directory): Ghost<bool>, Ghost(hidden): Ghost<bool>, Ghost(flushed): Ghost<bool>,
    Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, thread_perm: Tracked<&LockPerm>, pagetable_perm: Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_perm.view().state() is WriteLock,
        thread_perm.view().thread_id() == old(lctx).thread_id(),
        thread_perm.view().token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g >= 1,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Mmap1g { range, mapped, directory, hidden, flushed }),
        mapped < range.len,
        range.view()[mapped as int] == va,
        old(krnl).pt_mp.dom().contains(pagetable),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pagetable_perm.view().state() is WriteLock,
        pagetable_perm.view().thread_id() == old(lctx).thread_id(),
        pagetable_perm.view().token() == old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        va_1g_valid(va),
        ({
            let table = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable);
            &&& table.kernel_l4_end() <= spec_v2l4index(va)
            &&& !table.mapping_1g().dom().contains(va)
            &&& table.spec_resolve_mapping_l4(spec_v2l4index(va)) is Some
            &&& table.spec_nonempty_l3(spec_v2l4index(va), spec_v2l3index(va)) is None
        }),
    ensures
        final(krnl).inv(),
        final(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view().push(final(steps).view().last()),
        mmap_1g_leaf_step_pre(final(steps).view().last().old_u, cpu_id),
        mmap_1g_leaf_step(final(steps).view().last().old_u, final(steps).view().last().new_u, cpu_id),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view_lock() == old(krnl).cpu_arr.spec_index(cpu_id).view().view_lock(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().is_init() == old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata() == old(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            quota_1g: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g, syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            ..old(krnl).thrd_mp.spec_index(thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g - 1,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Mmap1g { range, mapped: (mapped + 1) as usize, directory: false, hidden, flushed }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited,
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).pt_mp.dom().contains(pagetable),
        final(krnl).pt_mp.spec_index(pagetable).locking_thread() == old(krnl).pt_mp.spec_index(pagetable).locking_thread(),
        final(krnl).pt_mp.spec_index(pagetable).being_killed() == old(krnl).pt_mp.spec_index(pagetable).being_killed(),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr == old(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.kernel_l4_end == old(krnl).pt_mp.spec_index(pagetable).view().higher.kernel_l4_end,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus == old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.cr3 == old(krnl).pt_mp.spec_index(pagetable).view().higher.cr3,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.pcid == old(krnl).pt_mp.spec_index(pagetable).view().higher.pcid,
        ({
            let pre = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable);
            let post = whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable);
            &&& post.mapping_1g() == pre.mapping_1g().insert(va, post.mapping_1g().spec_index(va))
            &&& post.mapping_1g().spec_index(va).present
            &&& post.mapping_1g().spec_index(va).write
            &&& !post.mapping_1g().spec_index(va).execute_disable
            &&& post.mapping_4k() == pre.mapping_4k()
            &&& post.mapping_2m() == pre.mapping_2m()
            &&& post.lower == pre.lower
        }),
        forall|l4i: L4Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i)]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l4(l4i),
        forall|l4i: L4Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_l4(l4i)]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_l4(l4i) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_l4(l4i),
        forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l3(l4i, l3i)]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l3(l4i, l3i) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_resolve_mapping_l3(l4i, l3i),
        forall|l4i: L4Index, l3i: L3Index| #![trigger whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_l3(l4i, l3i)]
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i) && pei_valid(l3i)
                ==> whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).spec_nonempty_l3(l4i, l3i) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).spec_nonempty_l3(l4i, l3i),
{
    proof {
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl);
        spec_va_1g_valid_index_roundtrip(va);
        krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
        pagetable_lower_backup_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
    }
    let (pg_ptr, Tracked(page_lock_perm)) = allocate_free_1g_page(krnl, thrd_ptr, ctn_ptr, Tracked(&mut *lctx), Tracked(&mut *steps), thread_perm);
    let pg_idx = page_ptr2page_index(pg_ptr);
    let ghost staged_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
    let ghost section_start = *krnl;
    proof {
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
    }
    map_owned_1g_page(krnl, pg_ptr, thrd_ptr, pagetable, va, Tracked(&mut *lctx), Tracked(&page_lock_perm), thread_perm, pagetable_perm);
    let ghost leaf_k = *krnl;
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
    proof {
        let unlocked_k = *krnl;
        let unlocked_lctx = *lctx;
        assert(typed_lock_maps_unchanged(old(lctx), lctx)) by {
            map_insert_twice_implies_eq_last_insert(old(lctx).page_lock_map(), pg_idx, TypedHeldLock { lock_id: staged_page_lock_id, mode: TypedLockMode::Write },
                TypedHeldLock { lock_id: leaf_k.pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write });
            broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
        };
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
        assert_maps_equal!(krnl.pt_lower.view(), section_start.pt_lower.view().insert(pagetable, krnl.pt_lower.view().spec_index(pagetable)));
        assert(kernel_process_1g_mapping_changed(&steps.snapshot_k(), &*krnl, prc_ptr, pagetable, va)) by { reveal(kernel_process_1g_mapping_changed); };
        krnl.kernel_step_boundary_process_1g_mapping_changed(&mut *lctx, &mut *steps, prc_ptr, pagetable, va);
        mmap_1g_leaf_step_from_k(&section_start, &unlocked_k, &unlocked_lctx, cpu_id, thrd_ptr, prc_ptr, pagetable, va, range, mapped, directory, hidden, flushed);
        assert_sets_equal!(krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view(), old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_1g.view());
        krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
        krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
    }
}
} // verus!

// ---- syscall_mmap_1g_map_range.rs ----
verus! {
/// Map every page of `range`, whose 1G slots no 1G leaf maps and whose L3 entries link no L2 page, under the big write lock of `pagetable`, in order: install the L3 directory page under a missing L4 entry as one directory step, then publish the page's present, writable, executable 1G
/// leaf as one leaf step. Only the range's 1G leaves and the installed L4 entries change in the table.
pub(super) fn mmap_1g_map_range(
    krnl: &mut KernelK, range: &VaRange1g, pagetable: RwLockPageTableRoot, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId,
    Ghost(cr3): Ghost<PageTableRoot>, Ghost(pcid): Ghost<Pcid>, Ghost(hidden): Ghost<bool>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>,
    thread_perm: Tracked<&LockPerm>, pagetable_perm: Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).page_lock_map().dom().is_empty(),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(steps).snapshot_k() == *old(krnl),
        index_valid(NUM_CPUS, cpu_id),
        old(lctx).cpu_id() == cpu_id,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3 == cr3,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid == pcid,
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        pcid != KERNEL_DEFAULT_PCID,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_perm.view().state() is WriteLock,
        thread_perm.view().thread_id() == old(lctx).thread_id(),
        thread_perm.view().token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g >= range.len,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= range.len,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Mmap1g { range: *range, mapped: 0, directory: false, hidden, flushed: hidden }),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        !(old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).pt_mp.dom().contains(pagetable),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
        pagetable_perm.view().state() is WriteLock,
        pagetable_perm.view().thread_id() == old(lctx).thread_id(),
        pagetable_perm.view().token() == old(krnl).pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.cr3 == cr3,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
        old(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).leaves_present(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        old(krnl).pt_mp.spec_index(pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        range.wf(),
        range.len > 0,
        forall|j: int| #![trigger range.view()[j]] 0 <= j < range.len ==> {
            &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).mapping_1g().dom().contains(range.view()[j])
            &&& old(krnl).pt_mp.spec_index(pagetable).view().higher.spec_nonempty_l3(spec_v2l4index(range.view()[j]), spec_v2l3index(range.view()[j])) is None
        },
    ensures
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() + range.len <= final(steps).view().len(),
        forall|j: int| #![trigger final(steps).view()[j]] 0 <= j < old(steps).view().len() ==> final(steps).view()[j] == old(steps).view()[j],
        forall|j: int| #![trigger final(steps).view()[j]] old(steps).view().len() <= j < final(steps).view().len() ==> mmap_1g_middle_step(final(steps).view()[j], cpu_id),
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Acquire,
        held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view_lock() == old(krnl).cpu_arr.spec_index(cpu_id).view().view_lock(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().is_init() == old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata() == old(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            quota_1g: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g, quota_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            temp_allc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k, syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            ..old(krnl).thrd_mp.spec_index(thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g - range.len,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k - range.len <= final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k <= old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Mmap1g { range: *range, mapped: range.len, directory: false, hidden, flushed: hidden }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited,
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).prc_mp.dom().contains(prc_ptr),
        !final(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        !(final(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pcid == pcid,
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        final(krnl).pt_mp.dom().contains(pagetable),
        final(krnl).pt_mp.spec_index(pagetable).locking_thread() == old(krnl).pt_mp.spec_index(pagetable).locking_thread(),
        final(krnl).pt_mp.spec_index(pagetable).being_killed() == old(krnl).pt_mp.spec_index(pagetable).being_killed(),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.cr3 == cr3,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
        final(krnl).pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable).lower,
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).leaves_present(),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable).lower.hidden_l1_tables_in_locked_windows(),
        final(krnl).pt_mp.spec_index(pagetable).view().higher.no_hidden_user_l4_l3_entries(),
        forall|j: int| #![trigger range.view()[j]] 0 <= j < range.len ==> {
            let post = whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable);
            &&& post.mapping_1g().dom().contains(range.view()[j])
            &&& post.mapping_1g().spec_index(range.view()[j]).present
            &&& post.mapping_1g().spec_index(range.view()[j]).write
            &&& !post.mapping_1g().spec_index(range.view()[j]).execute_disable
        },
{
    hide(Set::is_empty);
    let ghost entry = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
    let ghost q1g = krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g;
    let ghost q4k = krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k;
    let ghost mut dirs: int = 0;
    let mut i: usize = 0;
    while i < range.len
        invariant
            entry == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable),
            q1g == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_1g,
            q4k == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            q1g >= range.len,
            q4k >= range.len,
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            index_valid(NUM_CPUS, cpu_id),
            old(lctx).cpu_id() == cpu_id,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable, TypedLockMode::Write),
            thread_perm.view().state() is WriteLock,
            thread_perm.view().thread_id() == old(lctx).thread_id(),
            thread_perm.view().token() == krnl.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            pagetable_perm.view().state() is WriteLock,
            pagetable_perm.view().thread_id() == old(lctx).thread_id(),
            pagetable_perm.view().token() == krnl.pt_mp.spec_index(pagetable).locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
            !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            range.wf(),
            i <= range.len,
            0 <= dirs <= i,
            steps.snapshot_k() == *krnl,
            steps.view().len() == old(steps).view().len() + i + dirs,
            forall|j: int| #![trigger steps.view()[j]] 0 <= j < old(steps).view().len() ==> steps.view()[j] == old(steps).view()[j],
            forall|j: int| #![trigger steps.view()[j]] old(steps).view().len() <= j < steps.view().len() ==> mmap_1g_middle_step(steps.view()[j], cpu_id),
            krnl.inv(),
            typed_lock_maps_aligned(krnl, lctx),
            typed_lock_maps_unchanged(old(lctx), lctx),
            lctx.cpu_id() == old(lctx).cpu_id(),
            lctx.thread_id() == old(lctx).thread_id(),
            lctx.lock_phase() is Acquire,
            held_locks_order_below(krnl, lctx, ALLOCATOR_CACHE_4K_MAJOR),
            krnl.cpu_arr.spec_index(cpu_id).view().view_lock() == old(krnl).cpu_arr.spec_index(cpu_id).view().view_lock(),
            krnl.cpu_arr.spec_index(cpu_id).view().is_init() == old(krnl).cpu_arr.spec_index(cpu_id).view().is_init(),
            krnl.cpu_arr.spec_index(cpu_id).view().view_rodata() == old(krnl).cpu_arr.spec_index(cpu_id).view().view_rodata(),
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            krnl.cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
            krnl.thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
                quota_1g: krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g, quota_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
                temp_allc_cache_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k, syscall_progress: krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
                ..old(krnl).thrd_mp.spec_index(thrd_ptr).view()
            }),
            krnl.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            krnl.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_1g + i == q1g,
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k + dirs == q4k,
            krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Mmap1g { range: *range, mapped: i, directory: false, hidden, flushed: hidden }),
            krnl.thrd_mp.spec_index(thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited,
            krnl.thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            !krnl.thrd_mp.spec_index(thrd_ptr).being_killed(),
            krnl.ctn_mp.dom().contains(ctn_ptr),
            krnl.pt_mp.dom().contains(pagetable),
            krnl.pt_mp.spec_index(pagetable).locking_thread() == old(krnl).pt_mp.spec_index(pagetable).locking_thread(),
            krnl.pt_mp.spec_index(pagetable).being_killed() == old(krnl).pt_mp.spec_index(pagetable).being_killed(),
            krnl.pt_mp.spec_index(pagetable).view().higher.cr3 == cr3,
            krnl.pt_mp.spec_index(pagetable).view().higher.pcid == Some(pcid),
            krnl.pt_mp.spec_index(pagetable).view().higher.prc_ptr == prc_ptr,
            krnl.pt_mp.spec_index(pagetable).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
            krnl.pt_mp.spec_index(pagetable).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).lower == entry.lower,
            entry.lower.window_stale_cpus == Map::<(PageMapPtr, L2Index), Set<CpuId>>::empty(),
            entry.lower.hidden_l1_tables_in_locked_windows(),
            entry.leaves_present(),
            whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).leaves_present(),
            krnl.pt_mp.spec_index(pagetable).view().higher.no_hidden_user_l4_l3_entries(),
            forall|l4i: L4Index, l3i: L3Index| #![trigger krnl.pt_mp.spec_index(pagetable).view().higher.spec_nonempty_l3(l4i, l3i)]
                KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i)
                ==> krnl.pt_mp.spec_index(pagetable).view().higher.spec_nonempty_l3(l4i, l3i) == old(krnl).pt_mp.spec_index(pagetable).view().higher.spec_nonempty_l3(l4i, l3i),
            forall|j: int| #![trigger range.view()[j]] 0 <= j < range.len
                ==> old(krnl).pt_mp.spec_index(pagetable).view().higher.spec_nonempty_l3(spec_v2l4index(range.view()[j]), spec_v2l3index(range.view()[j])) is None,
            forall|j: int| #![trigger range.view()[j]] i <= j < range.len ==> !whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable).mapping_1g().dom().contains(range.view()[j]),
            forall|j: int| #![trigger range.view()[j]] 0 <= j < i ==> {
                let cur = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable);
                &&& cur.mapping_1g().dom().contains(range.view()[j])
                &&& cur.mapping_1g().spec_index(range.view()[j]).present
                &&& cur.mapping_1g().spec_index(range.view()[j]).write
                &&& !cur.mapping_1g().spec_index(range.view()[j]).execute_disable
            },
        decreases range.len - i,
    {
        let va = range.index(i);
        let l4i = v2l4index(va);
        proof {
            spec_va_1g_valid_index_roundtrip(va); pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable);
            container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr);
        }
        let l4_entry = krnl.pt_mp.borrow_typed(pagetable, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), pagetable_perm).higher.get_entry_l4(l4i);
        if l4_entry.is_none() {
            proof { container_objects_wf_at(krnl.ctn_mp, ctn_ptr); }
            let alloc_ptr_4k = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().allc_ptr_4k;
            proof {
                container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
                krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
                krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
                process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
                process_objects_wf_at(krnl.prc_mp, prc_ptr); process_emptied_threads_wf_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr);
            }
            let ghost before = steps.view();
            install_one_mmap_1g_directory_page(krnl, alloc_ptr_4k, thrd_ptr, prc_ptr, ctn_ptr, cpu_id, pagetable, l4i, Tracked(&mut *lctx), Tracked(&mut *steps), thread_perm,
                pagetable_perm);
            proof {
                mmap_1g_middle_steps_from_directory(&*steps, before, old(steps).view().len() as int, cpu_id);
                dirs = dirs + 1;
                krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
                krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable);
            }
        }
        let ghost directory = l4_entry is None;
        let ghost before = steps.view();
        mmap_1g_map_one_leaf(krnl, thrd_ptr, prc_ptr, ctn_ptr, cpu_id, pagetable, va, Ghost(*range), Ghost(i), Ghost(directory), Ghost(hidden), Ghost(hidden), Tracked(&mut *lctx),
            Tracked(&mut *steps), thread_perm, pagetable_perm);
        proof {
            mmap_1g_middle_steps_from_leaf(&*steps, before, old(steps).view().len() as int, cpu_id);
            container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr);
        }
        i = i + 1;
    }
    proof {
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
        process_objects_wf_at(krnl.prc_mp, prc_ptr); process_emptied_threads_wf_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr);
    }
}
} // verus!

// ---- syscall_mmap_1g_precheck.rs ----
verus! {
/// Whether no 1G, 2M, or 4K leaf of the pagetable `pagetable_ptr` maps inside a 1G slot of `range`, read under this thread's write lock on it. When one does, `ret.1` is the first such page, with the 2M leaf `ret.2` or the 4K leaf `ret.3` of its slot as the witness, or its 1G leaf when
/// both are None. No krnl or LocalContext state changes.
pub(super) fn mmap_1g_precheck(krnl: &KernelK, range: &VaRange1g, pagetable_ptr: RwLockPageTableRoot, Tracked(lctx): Tracked<&LocalContext>,
    Tracked(pagetable_lock_perm): Tracked<&LockPerm>) -> (ret: (bool, Ghost<int>, Ghost<Option<L2Index>>, Ghost<Option<(L4Index, L3Index, L2Index, L1Index)>>))
    requires
        krnl.inv(),
        range.wf(),
        krnl.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        krnl.pt_mp.dom().contains(pagetable_ptr),
        krnl.pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == lctx.thread_id(),
        pagetable_lock_perm.token() == krnl.pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
    ensures
        ret.0 ==> forall|j: int| #![trigger range.view()[j]] 0 <= j < range.len ==> {
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
            let idx = spec_va2index(range.view()[j]);
            &&& !table.mapping_1g().dom().contains(range.view()[j])
            &&& forall|l2i: L2Index| #![trigger table.mapping_2m().dom().contains(spec_index2va((idx.0, idx.1, l2i, 0)))] pei_valid(l2i)
                ==> !table.mapping_2m().dom().contains(spec_index2va((idx.0, idx.1, l2i, 0)))
            &&& forall|l2i: L2Index, l1i: L1Index| #![trigger table.mapping_4k().dom().contains(spec_index2va((idx.0, idx.1, l2i, l1i)))] pei_valid(l2i) && pei_valid(l1i)
                ==> !table.mapping_4k().dom().contains(spec_index2va((idx.0, idx.1, l2i, l1i)))
        },
        !ret.0 ==> {
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
            let at_va = range.view()[ret.1.view()];
            let idx = spec_va2index(at_va);
            &&& 0 <= ret.1.view() < range.len
            &&& ret.2.view() is Some ==> pei_valid(ret.2.view()->Some_0) && table.mapping_2m().dom().contains(spec_index2va((idx.0, idx.1, ret.2.view()->Some_0, 0)))
            &&& ret.3.view() is Some ==> {
                let f = ret.3.view()->Some_0;
                &&& f.0 == idx.0 && f.1 == idx.1 && pei_valid(f.2) && pei_valid(f.3)
                &&& table.mapping_4k().dom().contains(spec_index2va(f))
            }
            &&& ret.2.view() is None && ret.3.view() is None ==> table.mapping_1g().dom().contains(at_va)
        },
{
    proof {
        assert(krnl.pt_mp.perms_wf() && krnl.pt_mp.spec_index(pagetable_ptr).inv()) by { pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable_ptr); };
        assert(krnl.pt_lower.view().dom().contains(pagetable_ptr) && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).wf()) by {
            pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
        };
    }
    let pagetable = krnl.pt_mp.borrow_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(pagetable_lock_perm));
    let tracked lower = krnl.pt_lower.borrow().tracked_borrow(pagetable_ptr);
    let ghost table = WholePageTable { higher: pagetable.higher, lower: *lower };
    let mut i: usize = 0;
    while i < range.len
        invariant
            table == whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr),
            table.higher == pagetable.higher,
            table.lower == *lower,
            table.wf(),
            range.wf(),
            i <= range.len,
            pagetable.higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
            typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
            forall|j: int| #![trigger range.view()[j]] 0 <= j < i ==> {
                let idx = spec_va2index(range.view()[j]);
                &&& !table.mapping_1g().dom().contains(range.view()[j])
                &&& forall|l2i: L2Index| #![trigger table.mapping_2m().dom().contains(spec_index2va((idx.0, idx.1, l2i, 0)))] pei_valid(l2i)
                    ==> !table.mapping_2m().dom().contains(spec_index2va((idx.0, idx.1, l2i, 0)))
                &&& forall|l2i: L2Index, l1i: L1Index| #![trigger table.mapping_4k().dom().contains(spec_index2va((idx.0, idx.1, l2i, l1i)))] pei_valid(l2i) && pei_valid(l1i)
                    ==> !table.mapping_4k().dom().contains(spec_index2va((idx.0, idx.1, l2i, l1i)))
            },
        decreases range.len - i,
    {
        let va = range.index(i);
        let (l4i, l3i, _, _) = va2index(va);
        proof { spec_va_1g_valid_index_roundtrip(va); spec_va_4k_index_roundtrip_at(va, l4i, l3i, 0usize, 0usize); pagetable.higher.wf_mapping_1g_at(l4i, l3i); }
        let mut l3_entry: Option<PageEntry> = None;
        if let Some(l4_entry) = pagetable.higher.get_entry_l4(l4i) {
            if pagetable.higher.get_entry_1g_l3(l4i, l3i, &l4_entry).is_some() { return (false, Ghost(i as int), Ghost(None), Ghost(None)); }
            l3_entry = pagetable.higher.get_entry_l3(l4i, l3i, &l4_entry);
        }
        let mut l2i: usize = 0;
        while l2i < 512
            invariant
                table == whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr),
                table.higher == pagetable.higher,
                table.lower == *lower,
                table.wf(),
                range.wf(),
                i < range.len,
                va == range.view()[i as int],
                spec_va2index(va) == (l4i, l3i, 0usize, 0usize),
                KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i),
                pagetable.higher.kernel_l4_end == KERNEL_MEM_END_L4INDEX,
                typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
                l3_entry == pagetable.higher.spec_resolve_mapping_l3(l4i, l3i),
                l2i <= 512,
                forall|k: L2Index| #![trigger table.mapping_2m().dom().contains(spec_index2va((l4i, l3i, k, 0)))] pei_valid(k) && k < l2i ==> !table.mapping_2m().dom().contains(spec_index2va((l4i, l3i, k, 0))),
            decreases 512 - l2i,
        {
            proof { table.wf_mapping_2m_at(l4i, l3i, l2i); }
            if let Some(l3e) = &l3_entry {
                if pagetable.higher.get_entry_2m_l2(Tracked(lower), Ghost(pagetable_ptr), Tracked(lctx), l4i, l3i, l2i,
                    l3e).is_some() { return (false, Ghost(i as int), Ghost(Some(l2i)), Ghost(None)); }
            }
            l2i = l2i + 1;
        }
        let end_va = index2va((l4i, l3i, 511, 511));
        proof {
            spec_va_4k_index_roundtrip_at(end_va, l4i, l3i, 511usize, 511usize);
            assert(((l4i as usize) << 39 | (l3i as usize) << 30 | (0usize) << 21 | (0usize) << 12) <= ((l4i as usize) << 39 | (l3i as usize) << 30 | (511usize) << 21 | (511usize) << 12))
                by (bit_vector) requires l4i < 512, l3i < 512;
        }
        if !pagetable.higher.mapping_4k_va_range_empty(Tracked(lower), Ghost(pagetable_ptr), Tracked(lctx), va, end_va) {
            let found = pagetable.higher.next_mapped_4k_from(Tracked(lower), Ghost(pagetable_ptr), Tracked(lctx), Ghost(spec_va2index(end_va)), (l4i, l3i, 0, 0));
            return (false, Ghost(i as int), Ghost(None), Ghost(found));
        }
        i = i + 1;
    }
    (true, Ghost(0), Ghost(None), Ghost(None))
}
} // verus!
