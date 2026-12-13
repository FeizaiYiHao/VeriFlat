use vstd::prelude::*;
use crate::*;
use super::syscall_ipc_pages_check::ipc_pages_target_free;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_share_caller_4k_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_share_caller_4k_trace::*;
use super::syscall_ipc_share_caller_4k_lock::share_caller_4k_release_tables;

verus! {
/// The checks of a caller share under both locked page tables after the user-range checks: every source page is mapped, no source
/// page maps device memory, and no target page has a 4K, 2M, or 1G leaf. A passed check makes the source range owner-compatible with
/// the source table's own container `ctn_ptr`.
pub(super) fn share_caller_4k_check(
    krnl: &KernelK, source_range: &VaRange4k, target_range: &VaRange4k, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot,
    Ghost(ctn_ptr): Ghost<RwLockContainerPtr>, Tracked(lctx): Tracked<&LocalContext>, Tracked(source_pagetable_lock_perm): Tracked<&LockPerm>,
    Tracked(target_pagetable_lock_perm): Tracked<&LockPerm>,
) -> (ret: (RetValueType, Ghost<Option<(L4Index, L3Index, L2Index, L1Index)>>))
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        krnl.pt_mp.dom().contains(source_pagetable),
        krnl.pt_mp.dom().contains(target_pagetable),
        krnl.ctn_mp.dom().contains(ctn_ptr),
        krnl.prc_mp.spec_index(krnl.pt_mp.spec_index(source_pagetable).view().higher.prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == lctx.thread_id(),
        krnl.pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        target_pagetable_lock_perm.thread_id() == lctx.thread_id(),
        target_pagetable_lock_perm.state() is WriteLock ==> typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_pagetable, TypedLockMode::Write),
        target_pagetable_lock_perm.state() is WriteLock ==> target_pagetable_lock_perm.token() == krnl.pt_mp.spec_index(target_pagetable).locking_thread()->Write_lock_id,
        target_pagetable_lock_perm.state() is ReadLock ==> typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_pagetable, TypedLockMode::Read),
        target_pagetable_lock_perm.state() is ReadLock ==> krnl.pt_mp.spec_index(target_pagetable).read_lock_perm_match(&target_pagetable_lock_perm),
        source_range.wf(),
        source_range.len > 0,
        target_range.wf(),
        target_range.len > 0,
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)] va_range_2m_windows(*source_range).contains(w)
            && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            ==> lctx.pagetable_window_lock_map().dom().contains((source_pagetable, w)),
        target_pagetable_lock_perm.state() is ReadLock
            ==> forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)] va_range_2m_windows(*target_range).contains(w)
            && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            ==> lctx.pagetable_window_lock_map().dom().contains((target_pagetable, w)),
    ensures
        ({
            let source_table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable);
            let target_table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
            let target_start = spec_va2index(target_range.start);
            let target_end = spec_va2index(target_range.view().spec_index(target_range.len - 1));
            let target_clear = target_table.spec_mapping_4k_range_empty(target_start, target_end) && forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !target_table.mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !target_table.mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !target_table.mapping_4k().dom().contains(target_range.view().spec_index(j))
            };
            let found = ret.1.view();
            &&& ret.0 == if !(forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                    &&& source_table.mapping_4k().dom().contains(source_range.view().spec_index(j))
                    &&& source_table.mapping_4k().spec_index(source_range.view().spec_index(j)).present
                }) { RetValueType::ErrorIpcSourceUnmapped }
                else if !source_table.spec_mapping_4k_va_range_ram(source_range) { RetValueType::ErrorIpcPageOwnerMismatch }
                else if !target_clear { RetValueType::ErrorVaInUse }
                else { RetValueType::Success }
            &&& ret.0 is ErrorVaInUse && found is Some ==> {
                let f = found->Some_0;
                &&& pei_valid(f.0) && pei_valid(f.1) && pei_valid(f.2) && pei_valid(f.3)
                &&& spec_l4_index_path_le(target_start, f)
                &&& spec_l4_index_path_le(f, target_end)
                &&& target_table.mapping_4k().dom().contains(spec_index2va(f))
            }
            &&& ret.0 is ErrorVaInUse && found is None ==> target_table.spec_mapping_4k_range_empty(target_start, target_end)
            &&& ret.0 is ErrorVaInUse && found is None ==> target_table.spec_mapping_4k_va_range_empty(target_range.start, target_range.view().spec_index(target_range.len - 1))
            &&& ret.0 is Success ==> share_mapping_4k_range_owner_compatible(krnl, source_pagetable, ctn_ptr, source_range)
        }),
        ret.0 is Success ==> forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
            &&& lctx.pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
        },
{
    let (present, ram) = share_mapping_4k_source_precheck(krnl, source_range, source_pagetable, Tracked(lctx), Tracked(source_pagetable_lock_perm));
    if !present {
        return (RetValueType::ErrorIpcSourceUnmapped, Ghost(None));
    }
    if !ram {
        return (RetValueType::ErrorIpcPageOwnerMismatch, Ghost(None));
    }
    let (free, found) = ipc_pages_target_free(krnl, target_range, target_pagetable, Tracked(lctx), Tracked(target_pagetable_lock_perm));
    if !free {
        return (RetValueType::ErrorVaInUse, found);
    }
    proof {
        share_mapping_4k_range_owner_compatible_own_container(krnl, source_pagetable, ctn_ptr, source_range);
        va_range_2m_windows_contains_window_of_first_n_pages(*source_range, source_range.len as int); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable);
    }
    (RetValueType::Success, Ghost(None))
}

/// After entering a caller share in `phase` (and, to fill, after building any missing target directories and the downgrade): shares every source page into
/// the read-held page table of the caller's process under the held windows, then releases the windows, both page tables, the caller,
/// the running thread, and the cpu in one exit step, which clears the running thread's progress.
pub(super) fn share_caller_4k_share_and_exit(
    krnl: &mut KernelK, source_range: &VaRange4k, target_range: &VaRange4k, cpu_id: CpuId, Ghost(prc_ptr): Ghost<RwLockProcessPtr>, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    caller_process: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot,
    Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(thread_lock_perm): Tracked<LockPerm>,
    Tracked(caller_lock_perm): Tracked<LockPerm>, Tracked(source_pagetable_lock_perm): Tracked<LockPerm>, Tracked(target_pagetable_lock_perm): Tracked<LockPerm>,
    Tracked(source_windows): Tracked<Map<WindowVa, LockPerm>>, Tracked(target_windows): Tracked<Map<WindowVa, LockPerm>>, Ghost(source_va): Ghost<VAddr>,
    Ghost(target_va): Ghost<VAddr>, Ghost(range): Ghost<usize>, Ghost(phase): Ghost<Map4kPhase>, Ghost(filled): Ghost<bool>, Ghost(entered): Ghost<Seq<KernelStep>>, Ghost(entered_k): Ghost<KernelK>,
)
    requires
        old(krnl).inv(),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        *source_range == spec_va_range_4k(source_va, range),
        *target_range == spec_va_range_4k(target_va, range),
        source_range.wf(),
        target_range.wf(),
        range > 0,
        phase is Read || phase is Fill,
        share_caller_4k_trace_after_enter(entered, cpu_id, *source_range, *target_range, phase),
        entered.len() <= old(steps).view().len() <= entered.len() + 3 * range + 1,
        forall|j: int| #![trigger old(steps).view()[j]] 0 <= j < entered.len() ==> old(steps).view()[j] == entered[j],
        forall|j: int| #![trigger old(steps).view()[j]] entered.len() <= j < old(steps).view().len() ==> share_caller_4k_middle_step(old(steps).view()[j], cpu_id),
        phase is Fill ==> entered.last().old_u == kernel_k_to_kernel_u(entered_k),
        phase is Fill && filled ==> index_valid(NUM_CPUS, cpu_id) && entered_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr)
            && entered_k.thrd_mp.dom().contains(thrd_ptr) && entered_k.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr) && entered_k.thrd_mp.dom().contains(caller_ptr)
            && entered_k.thrd_mp.spec_index(caller_ptr).view().quota_4k >= 3 * range,
        phase is Fill && !filled ==> entered.len() < old(steps).view().len() && share_caller_4k_downgrade_step_pre(old(steps).view()[entered.len() as int].old_u, cpu_id)
            && share_caller_4k_downgrade_step(old(steps).view()[entered.len() as int].old_u, old(steps).view()[entered.len() as int].new_u, cpu_id),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr, caller_ptr],
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.token() }),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == source_pagetable,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0,
            directory: old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_directory, origin: Share4kOrigin::ShareCaller4k }),
        old(krnl).thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
        caller_lock_perm.state() is WriteLock,
        caller_lock_perm.thread_id() == old(lctx).thread_id(),
        caller_lock_perm.token() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
        !old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_prc == caller_process,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().prc_pt_ptr == target_pagetable,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        prc_ptr != caller_process,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.dom().contains(caller_process),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        !old(krnl).prc_mp.spec_index(caller_process).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pt_ptr == source_pagetable,
        old(krnl).prc_mp.spec_index(caller_process).view().pt_ptr == target_pagetable,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        source_pagetable != target_pagetable,
        old(krnl).pt_mp.dom().contains(source_pagetable),
        old(krnl).pt_mp.dom().contains(target_pagetable),
        old(krnl).pt_mp.spec_index(source_pagetable).view().higher.prc_ptr == prc_ptr,
        old(krnl).pt_mp.spec_index(target_pagetable).view().higher.prc_ptr == caller_process,
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        target_pagetable_lock_perm.state() is ReadLock,
        target_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(target_pagetable).read_lock_perm_match(&target_pagetable_lock_perm),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && target_windows.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                ==> target_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger target_windows.dom().contains(w)] target_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& target_windows.index(w).state() is WriteLock
                &&& target_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: target_windows.index(w).thread_id(), lock_id: target_windows.index(w).token() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& old(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(va)
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& old(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(old(krnl), source_pagetable, ctn_ptr, source_range),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        share_caller_4k_syscall_trace(final(steps).view(), cpu_id, source_va, target_va, range, phase),
        final(steps).view().len() >= 2,
        forall|j: int| #![trigger final(steps).view()[j]] 0 <= j < entered.len() ==> final(steps).view()[j] == entered[j],
{
    broadcast use spec_va_4k_valid_index_roundtrip, spec_va_2m_valid_index_roundtrip, spec_index2va_2m_valid;
    proof { container_objects_wf_at(krnl.ctn_mp, ctn_ptr); }
    let target_allocator = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().allc_ptr_4k;
    let ghost share_before = steps.view();
    proof {
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, caller_process);
        container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
        assert({
            &&& share_4k_objects_k(*krnl, cpu_id).source_thrd == thrd_ptr && share_4k_objects_k(*krnl, cpu_id).quota_thrd == caller_ptr
            &&& share_4k_objects_k(*krnl, cpu_id).target == caller_process && share_4k_objects_k(*krnl, cpu_id).target_ctn == ctn_ptr
            &&& share_4k_objects_k(*krnl, cpu_id).transfer_source is None
        }) by { reveal(share_4k_objects_k); };
    }
    share_mapping_4k_build_and_share(
        krnl, source_range, target_range, target_allocator, thrd_ptr, caller_ptr, thrd_ptr, caller_process, ctn_ptr, cpu_id, source_pagetable, target_pagetable, false, None,
        Ghost(Share4kOrigin::ShareCaller4k), Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(&thread_lock_perm), Tracked(&caller_lock_perm), Tracked(&source_pagetable_lock_perm),
        Tracked(&target_pagetable_lock_perm), Tracked(None), Tracked(None), Tracked(&target_windows),
    );
    let ghost exit_k = *krnl;
    let ghost exit_before = steps.view();
    proof {
        share_caller_4k_middle_steps_from_share(&*steps, share_before, entered.len() as int, cpu_id);
        share_caller_4k_trace_middle_steps(&*steps, entered, cpu_id, *source_range, *target_range, phase, filled, entered_k, thrd_ptr, caller_ptr);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr);
        krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_pagetable);
        share_caller_4k_exit_step_pre_from_k(&*krnl, &*lctx, cpu_id, thrd_ptr, caller_ptr, prc_ptr, caller_process, source_pagetable, target_pagetable);
    }
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(None), Tracked(&*lctx), Tracked(&thread_lock_perm));
    share_caller_4k_release_tables(krnl, source_range, target_range, source_pagetable, target_pagetable, cpu_id, true, false, Tracked(&mut *lctx),
        Tracked(source_pagetable_lock_perm), Tracked(target_pagetable_lock_perm), Tracked(source_windows), Tracked(target_windows));
    let ghost unlocked_k = *krnl;
    let ghost unlocked_lctx = *lctx;
    krnl.wunlock_thread(caller_ptr, Tracked(&mut *lctx), Tracked(caller_lock_perm));
    let ghost caller_unlocked_k = *krnl;
    let ghost caller_unlocked_lctx = *lctx;
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&caller_unlocked_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        steps.end_kernel_step_thread_syscall_progress_changed(&*krnl, &*lctx, thrd_ptr);
        unlocked_k.thrd_mp.typed_lock_map_aligned_write_at(unlocked_lctx.thread_lock_map(), unlocked_lctx.thread_id(), caller_ptr);
        kernel_pagetable_pair_runlocked_and_progress_changed_implies_u_step(&exit_k, &unlocked_k, cpu_id, prc_ptr, caller_process, source_pagetable, target_pagetable, thrd_ptr);
        kernel_cpu_thread_lock_states_changed_implies_u_step(&caller_unlocked_k, &unlocked_k, &caller_unlocked_lctx, cpu_id, caller_ptr, None);
        kernel_cpu_and_thread_unlocked_implies_u_step(&caller_unlocked_k, &*krnl, cpu_id, thrd_ptr);
        share_caller_4k_exit_step_from_u(&exit_k, &unlocked_k, &caller_unlocked_k, kernel_k_to_kernel_u(*krnl), cpu_id, thrd_ptr, caller_ptr,
            prc_ptr, caller_process, source_pagetable, target_pagetable, whole_pagetable(unlocked_k.pt_mp, unlocked_k.pt_lower.view(), source_pagetable).lower.pt_window_locks,
            whole_pagetable(unlocked_k.pt_mp, unlocked_k.pt_lower.view(), target_pagetable).lower.pt_window_locks, krnl.cpu_op.view().view()[cpu_id as int]);
        share_caller_4k_trace_exit_step(&*steps, exit_before, kernel_k_to_kernel_u(exit_k), kernel_k_to_kernel_u(*krnl), cpu_id, source_va, target_va, range, phase);
    }
}

/// After the read attempt of a caller share set the running thread's progress: records the enter step from the syscall's entry state
/// `old(steps).snapshot_k()` to the current state, then shares every page and exits as `share_caller_4k_share_and_exit` does.
pub(super) fn share_caller_4k_enter_read_and_share(
    krnl: &mut KernelK, source_range: &VaRange4k, target_range: &VaRange4k, cpu_id: CpuId, Ghost(prc_ptr): Ghost<RwLockProcessPtr>, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    caller_process: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot,
    Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(thread_lock_perm): Tracked<LockPerm>,
    Tracked(caller_lock_perm): Tracked<LockPerm>, Tracked(source_pagetable_lock_perm): Tracked<LockPerm>, Tracked(target_pagetable_lock_perm): Tracked<LockPerm>,
    Tracked(source_windows): Tracked<Map<WindowVa, LockPerm>>, Tracked(target_windows): Tracked<Map<WindowVa, LockPerm>>, Ghost(source_va): Ghost<VAddr>,
    Ghost(target_va): Ghost<VAddr>, Ghost(range): Ghost<usize>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).lock_phase() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(steps).view().len() == 0,
        old(steps).snapshot_k().thrd_mp.dom().contains(thrd_ptr),
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        share_caller_4k_enter_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, *source_range, *target_range, Map4kPhase::Read),
        share_caller_4k_enter_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*old(krnl)), cpu_id, *source_range, *target_range, Map4kPhase::Read),
        *source_range == spec_va_range_4k(source_va, range),
        *target_range == spec_va_range_4k(target_va, range),
        source_range.wf(),
        target_range.wf(),
        range > 0,
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr, caller_ptr],
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable, target_pagetable],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.token() }),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        thread_lock_perm.state() is WriteLock,
        thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == source_pagetable,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range: *source_range, target_range: *target_range, shared: 0,
            directory: Map4kDirectory::None, origin: Share4kOrigin::ShareCaller4k }),
        old(krnl).thrd_mp.dom().contains(caller_ptr),
        caller_ptr != thrd_ptr,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), caller_ptr, TypedLockMode::Write),
        caller_lock_perm.state() is WriteLock,
        caller_lock_perm.thread_id() == old(lctx).thread_id(),
        caller_lock_perm.token() == old(krnl).thrd_mp.spec_index(caller_ptr).locking_thread()->Write_lock_id,
        !old(krnl).thrd_mp.spec_index(caller_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_prc == caller_process,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().prc_pt_ptr == target_pagetable,
        old(krnl).thrd_mp.spec_index(caller_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(caller_ptr).view().exited.view(),
        prc_ptr != caller_process,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        source_pagetable != target_pagetable,
        old(krnl).pt_mp.dom().contains(source_pagetable),
        old(krnl).pt_mp.dom().contains(target_pagetable),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable).read_lock_perm_match(&source_pagetable_lock_perm),
        target_pagetable_lock_perm.state() is ReadLock,
        target_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(target_pagetable).read_lock_perm_match(&target_pagetable_lock_perm),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == source_pagetable && source_windows.dom().contains(w) || p == target_pagetable && target_windows.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
            va_range_2m_windows(*source_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                ==> source_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger source_windows.dom().contains(w)] source_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (source_pagetable, w), TypedLockMode::Write)
                &&& source_windows.index(w).state() is WriteLock
                &&& source_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_locking_thread(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: source_windows.index(w).thread_id(), lock_id: source_windows.index(w).token() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).lower.l2_entry_hides_l1(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|w: WindowVa| #![trigger va_range_2m_windows(*target_range).contains(w)]
            va_range_2m_windows(*target_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                ==> target_windows.dom().contains(w),
        forall|w: WindowVa| #![trigger target_windows.dom().contains(w)] target_windows.dom().contains(w) ==> {
                &&& va_range_2m_windows(*target_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (target_pagetable, w), TypedLockMode::Write)
                &&& target_windows.index(w).state() is WriteLock
                &&& target_windows.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_locking_thread(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: target_windows.index(w).thread_id(), lock_id: target_windows.index(w).token() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).lower.l2_entry_hides_l1(
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let va = target_range.view().spec_index(j);
                &&& old(lctx).pagetable_window_lock_map().dom().contains((target_pagetable, window_of(va)))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va)) is Some
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable).mapping_4k().dom().contains(va)
            },
        forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                &&& old(lctx).pagetable_window_lock_map().dom().contains((source_pagetable, window_of(source_range.view().spec_index(j))))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().dom().contains(source_range.view().spec_index(j))
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable).mapping_4k().spec_index(source_range.view().spec_index(j)).present
            },
        share_mapping_4k_range_owner_compatible(old(krnl), source_pagetable, ctn_ptr, source_range),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        share_caller_4k_syscall_trace(final(steps).view(), cpu_id, source_va, target_va, range, Map4kPhase::Read),
        final(steps).view().len() >= 2,
{
    let ghost entered_k = *krnl;
    proof {
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        share_caller_4k_trace_enter_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(entered_k), cpu_id, *source_range,
            *target_range, Map4kPhase::Read);
        va_range_2m_windows_contains_window_of_first_n_pages(*source_range, range as int); va_range_2m_windows_contains_window_of_first_n_pages(*target_range, range as int);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, caller_process);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr);
        assert(share_mapping_4k_range_owner_compatible(&*krnl, source_pagetable, ctn_ptr, source_range)) by {
            container_thread_wf_uppertree_at(entered_k.ctn_mp, entered_k.thrd_mp, caller_ptr); container_thread_wf_uppertree_at(krnl.ctn_mp, krnl.thrd_mp, caller_ptr);
            container_uppertree_seq_wf_implies_ancestors_in_dom(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr);
        };
    }
    let ghost entered = steps.view();
    share_caller_4k_share_and_exit(krnl, source_range, target_range, cpu_id, Ghost(prc_ptr), thrd_ptr, caller_ptr, caller_process, ctn_ptr, source_pagetable, target_pagetable,
        Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(cpu_lock_perm), Tracked(thread_lock_perm), Tracked(caller_lock_perm), Tracked(source_pagetable_lock_perm),
        Tracked(target_pagetable_lock_perm), Tracked(source_windows), Tracked(target_windows), Ghost(source_va), Ghost(target_va), Ghost(range), Ghost(Map4kPhase::Read), Ghost(false),
        Ghost(entered), Ghost(entered_k));
}
} // verus!
