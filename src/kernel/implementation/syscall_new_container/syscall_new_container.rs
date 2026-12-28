use vstd::prelude::*;
use crate::*;
use super::syscall_new_container_commit::commit_new_container;
use super::syscall_new_container_spec::*;
use super::syscall_new_container_trace::*;
use super::syscall_new_container_lock_owners::{new_container_lock_process_and_thread, new_container_lock_source_windows};
use super::syscall_new_container_release_source::new_container_release_source_table;

verus! {
/// Exec state handed from the lock-and-check prefix of `syscall_new_container` to its commit.
pub(super) struct NewContainerEntryLocked {
    pub parent_ctn_ptr: RwLockContainerPtr, pub parent_prc_ptr: RwLockProcessPtr, pub current_thrd_ptr: RwLockThreadPtr,
    pub source_pt_ptr: RwLockPageTableRoot, pub parent_cpu_set: RwLockCpuSetPtr, pub source_range: VaRange4k,
    pub edp_ptr: Option<RwLockEndpointPtr>, pub edp_slot: EndpointIdx,
    pub cpu_lock_perm: Tracked<LockPerm>, pub ctn_lock_perm: Tracked<LockPerm>, pub prc_lock_perm: Tracked<LockPerm>,
    pub thrd_lock_perm: Tracked<LockPerm>, pub source_pt_lock_perm: Tracked<LockPerm>, pub cpu_set_lock_perm: Tracked<LockPerm>,
    pub edp_lock_perm: Tracked<Option<LockPerm>>, pub source_window_perms: Tracked<Map<WindowVa, LockPerm>>,
}

/// Exec state handed from the owner-locking prefix of `new_container_lock_entry` to its endpoint, pagetable, and cpu-set checks.
pub(super) struct NewContainerOwnersLocked {
    pub parent_ctn_ptr: RwLockContainerPtr, pub parent_prc_ptr: RwLockProcessPtr, pub current_thrd_ptr: RwLockThreadPtr,
    pub source_pt_ptr: RwLockPageTableRoot, pub parent_cpu_set: RwLockCpuSetPtr, pub source_range: VaRange4k, pub edp_ptr: Option<RwLockEndpointPtr>,
    pub cpu_lock_perm: Tracked<LockPerm>, pub ctn_lock_perm: Tracked<LockPerm>, pub prc_lock_perm: Tracked<LockPerm>, pub thrd_lock_perm: Tracked<LockPerm>,
}

/// Releases every lock `new_container_lock_entry` holds once its source or CPU-set check fails, the container first, and ends
/// the release step; `cpu_set_unlocked_k` is the kernel just before the CPU set was locked. The source table is read-held, and when
/// `windows_held` its existing windows over `source_range` are held with perms `source_window_perms`.
fn new_container_release_entry_locks(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr,
    prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, cpu_set_ptr: RwLockCpuSetPtr, endpoint: Option<RwLockEndpointPtr>,
    source_range: &VaRange4k, windows_held: bool, Ghost(cpu_set_unlocked_k): Ghost<KernelK>, Tracked(cpu_lock_perm): Tracked<LockPerm>,
    Tracked(container_lock_perm): Tracked<LockPerm>, Tracked(process_lock_perm): Tracked<LockPerm>, Tracked(thread_lock_perm): Tracked<LockPerm>,
    Tracked(pagetable_lock_perm): Tracked<LockPerm>, Tracked(cpu_set_lock_perm): Tracked<LockPerm>, Tracked(endpoint_lock_perm): Tracked<Option<LockPerm>>,
    Tracked(source_window_perms): Tracked<Map<WindowVa, LockPerm>>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, edp_mp: old(krnl).edp_mp,
            pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, cpu_set_mp: old(krnl).cpu_set_mp, ..old(steps).snapshot_k() }),
        *old(krnl) == (KernelK { cpu_set_mp: old(krnl).cpu_set_mp, ..cpu_set_unlocked_k }),
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).cpu_op == old(steps).snapshot_k().cpu_op,
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is InStep,
        old(krnl).ctn_mp.unchanged_except(&old(steps).snapshot_k().ctn_mp, ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view() == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).view(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_rodata(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost() == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_ghost(),
        !old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).value.view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view(),
        old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, prc_ptr),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        old(krnl).pt_mp.unchanged_except(&old(steps).snapshot_k().pt_mp, pagetable_ptr),
        old(krnl).pt_lower.view() =~= old(steps).snapshot_k().pt_lower.view().insert(pagetable_ptr, old(krnl).pt_lower.view().spec_index(pagetable_ptr)),
        !windows_held ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.pt_window_locks == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pagetable_ptr).lower.pt_window_locks,
        windows_held ==> pagetable_window_locks_after_unlocking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.pt_window_locks, *source_range)
            == whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), pagetable_ptr).lower.pt_window_locks,
        old(krnl).cpu_set_mp.unchanged_except(&cpu_set_unlocked_k.cpu_set_mp, cpu_set_ptr),
        match endpoint { Some(p) => old(krnl).edp_mp.unchanged_except(&old(steps).snapshot_k().edp_mp, p), None => old(krnl).edp_mp == old(steps).snapshot_k().edp_mp },
        old(steps).snapshot_k().inv(),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn == ctn_ptr,
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().current_prc == Some(prc_ptr),
        old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(old(steps).snapshot_k().prc_mp.spec_index(prc_ptr).view_rodata().view().depth)),
        old(steps).snapshot_k().prc_mp.dom().contains(prc_ptr),
        old(steps).snapshot_k().ctn_mp.dom().contains(ctn_ptr),
        old(steps).snapshot_k().prc_mp.spec_index(prc_ptr).locking_thread() is None,
        old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        endpoint is Some ==> old(steps).snapshot_k().edp_mp.spec_index(endpoint->Some_0).locking_thread() is None,
        cpu_set_unlocked_k.cpu_set_mp.spec_index(cpu_set_ptr).locking_thread() is None,
        !cpu_set_unlocked_k.cpu_set_mp.spec_index(cpu_set_ptr).being_killed() && !old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).being_killed(),
        container_cpu_set_wf(cpu_set_unlocked_k.ctn_mp, cpu_set_unlocked_k.cpu_set_mp),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &cpu_set_unlocked_k),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= set![ctn_ptr],
        old(lctx).process_lock_map().dom() =~= set![prc_ptr],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).pagetable_lock_map().dom() =~= set![pagetable_ptr],
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (windows_held && p == pagetable_ptr && source_window_perms.dom().contains(w)),
        !windows_held ==> old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom() =~= set![cpu_set_ptr],
        endpoint is None ==> old(lctx).endpoint_lock_map().dom().is_empty(),
        endpoint is Some ==> old(lctx).endpoint_lock_map().dom() =~= set![endpoint->Some_0],
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id() && cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
        !old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed(),
        !old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        container_lock_perm.state() is WriteLock && container_lock_perm.thread_id() == old(lctx).thread_id() && container_lock_perm.token() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie,
        process_lock_perm.state() is WriteLock && process_lock_perm.thread_id() == old(lctx).thread_id() && process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        thread_lock_perm.state() is WriteLock && thread_lock_perm.thread_id() == old(lctx).thread_id() && thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        pagetable_lock_perm.state() is ReadLock && pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        {
            let entry = old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr);
            &&& entry.inv() && !entry.wlocked() && !entry.locked_by_thread(old(lctx).thread_id())
            &&& old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread() == (RwLockState::Read {
                reader_mp: (if entry.locking_thread() is Read { entry.locking_thread()->Read_reader_mp } else { Map::empty() }).insert(old(lctx).thread_id(), pagetable_lock_perm.token()),
            })
        },
        windows_held ==> {
            let table = whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr);
            &&& source_range.wf() && source_range.len > 0
            &&& table.kernel_l4_end() <= spec_va2index(source_range.start).0
            &&& forall|w: WindowVa| #![trigger va_range_2m_windows(*source_range).contains(w)]
                va_range_2m_windows(*source_range).contains(w) && table.higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> source_window_perms.dom().contains(w)
            &&& forall|w: WindowVa| #![trigger source_window_perms.dom().contains(w)] source_window_perms.dom().contains(w) ==> {
                &&& va_range_2m_windows(*source_range).contains(w)
                &&& table.higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (pagetable_ptr, w), TypedLockMode::Write)
                &&& source_window_perms.index(w).state() is WriteLock && source_window_perms.index(w).thread_id() == old(lctx).thread_id()
                &&& table.lower.l2_locking_thread(table.window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)) == (RwLockState::Write { thrd_id: source_window_perms.index(w).thread_id(), lock_id: source_window_perms.index(w).token() })
                &&& table.window_leaves_present(w)
                &&& !table.lower.window_stale_cpus.dom().contains((table.window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !table.lower.l2_entry_hides_l1(table.window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            }
        },
        old(krnl).cpu_set_mp.dom().contains(cpu_set_ptr),
        typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), cpu_set_ptr, TypedLockMode::Write),
        cpu_set_lock_perm.state() is WriteLock && cpu_set_lock_perm.thread_id() == old(lctx).thread_id() && cpu_set_lock_perm.token() == old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).locking_thread()->Write_lock_id,
        (endpoint_lock_perm is Some) == (endpoint is Some),
        endpoint is Some ==> {
            let edp_ptr = endpoint->Some_0;
            &&& old(krnl).edp_mp.dom().contains(edp_ptr)
            &&& typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write)
            &&& endpoint_lock_perm->Some_0.state() is WriteLock
            &&& endpoint_lock_perm->Some_0.thread_id() == old(lctx).thread_id()
            &&& endpoint_lock_perm->Some_0.token() == old(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id
        },
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        container_release_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
        container_release_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
{
    hide(typed_lock_maps_aligned);
    krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
    krnl.wunlock_cpu_set(cpu_set_ptr, Tracked(&mut *lctx), Tracked(cpu_set_lock_perm));
    proof {
        // The container went first; the cpu set's relock lemma applies to the state that skips the container's release.
        let relocked = KernelK { cpu_set_mp: krnl.cpu_set_mp, ..cpu_set_unlocked_k };
        container_nonlock_fields_and_quotas_unchanged_for_cpu_set_relock(&cpu_set_unlocked_k, &relocked, cpu_set_ptr);
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&relocked, &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
    }
    new_container_release_source_table(krnl, cpu_id, Tracked(&mut *lctx), pagetable_ptr, source_range, windows_held, Ghost(steps.snapshot_k()), Tracked(pagetable_lock_perm), Tracked(source_window_perms));
    if endpoint.is_some() {
        let tracked endpoint_lock_perm = endpoint_lock_perm.tracked_unwrap();
        krnl.wunlock_endpoint(endpoint.unwrap(), Tracked(&mut *lctx), Tracked(endpoint_lock_perm));
    }
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
    krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
    }
}

/// Exec state handed from the first section of the container-creation syscalls, which locks the cpu and the parent container
/// and ends with the container lock step, to the second section.
pub(super) struct NewContainerFirstLocked {
    pub parent_ctn_ptr: RwLockContainerPtr, pub parent_prc_ptr: RwLockProcessPtr, pub current_thrd_ptr: RwLockThreadPtr, pub source_range: VaRange4k,
    pub cpu_lock_perm: Tracked<LockPerm>, pub ctn_lock_perm: Tracked<LockPerm>,
}

/// The state the second section starts from: `krnl` holds cpu `cpu_id` and its container `ctn`, write-locked through `cpu_perm`
/// and `ctn_perm`, the container for the depth of the running process `prc` of thread `thrd`, and `lctx` holds no other lock.
pub(super) open spec fn new_container_second_section_start(
    krnl: KernelK, lctx: LocalContext, cpu_id: CpuId, ctn: RwLockContainerPtr, prc: RwLockProcessPtr, thrd: RwLockThreadPtr, cpu_perm: LockPerm, ctn_perm: LockPerm,
) -> bool {
    let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
    let c = cpu.view().view();
    let container = krnl.ctn_mp.spec_index(ctn);
    let process = krnl.prc_mp.spec_index(prc);
    let thread = krnl.thrd_mp.spec_index(thrd).view();
    &&& index_valid(NUM_CPUS, cpu_id) && cpu_id == lctx.cpu_id()
    &&& krnl.inv()
    &&& lctx.lock_phase() is Acquire
    &&& typed_lock_maps_aligned(&krnl, &lctx)
    &&& lctx.page_lock_map().dom().is_empty() && lctx.endpoint_lock_map().dom().is_empty() && lctx.pagetable_lock_map().dom().is_empty() && lctx.pagetable_window_lock_map().dom().is_empty()
    &&& lctx.scheduler_lock_map().dom().is_empty() && lctx.pcid_allocator_lock_map().dom().is_empty() && lctx.cpu_set_lock_map().dom().is_empty()
    &&& lctx.iommu_table_lock_map().dom().is_empty() && lctx.iommu_root_table_lock_map().dom().is_empty() && lctx.pcid_needflush_lock_map().dom().is_empty()
    &&& lctx.pcid_counter_lock_map().dom().is_empty()
    &&& lctx.cpu_offline_flag_lock_map().dom().is_empty() && lctx.process_lock_map().dom().is_empty() && lctx.thread_lock_map().dom().is_empty()
    &&& lctx.holds_no_allocator_locks(PageSize::SZ4k) && lctx.holds_no_allocator_locks(PageSize::SZ2m) && lctx.holds_no_allocator_locks(PageSize::SZ1g)
    &&& lctx.cpu_lock_map().dom() =~= set![cpu_id]
    &&& lctx.container_lock_map().dom() =~= set![ctn]
    &&& lctx.container_lock_map().index(ctn).lock_id == dynamic_container_lock_id(ctn, container.view_rodata().view().depth, LockOwnerId::Some(process.view_rodata().view().depth))
    &&& typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write)
    &&& typed_lock_map_contains_mode(lctx.container_lock_map(), ctn, TypedLockMode::Write)
    &&& krnl.cpu_op.view().view()[cpu_id as int] is InStep
    &&& krnl.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)
    &&& c.state == CpuState::Running && c.current_thrd == Some(thrd) && c.owning_ctn == ctn && c.current_prc == Some(prc)
    &&& !cpu.being_killed()
    &&& krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == (c.current_cr3, c.current_pcid)
    &&& cpu_perm.state() is WriteLock && cpu_perm.thread_id() == lctx.thread_id() && cpu_perm.token() == cpu.locking_thread()->Write_lock_id
    &&& krnl.ctn_mp.dom().contains(ctn)
    &&& container.wlocked_by_thread(cpu_id)
    &&& !container.being_killed()
    &&& container.write_owner_u() == Some(LockOwnerId::Some(process.view_rodata().view().depth))
    &&& container.view_rodata().view().depth == c.ctn_depth
    &&& ctn_perm.state() is WriteLock && ctn_perm.thread_id() == lctx.thread_id() && ctn_perm.token() == container.locking_thread()->Write_lock_id
    &&& krnl.prc_mp.dom().contains(prc)
    &&& process.view_rodata().view().owning_ctn == ctn
    &&& !process.view().zombie
    &&& process.view_rodata().view().depth == c.prc_depth
    &&& process.view_rodata().view().ctn_depth == container.view_rodata().view().depth
    &&& krnl.thrd_mp.dom().contains(thrd)
    &&& thread.state == (ThreadState::RUNNING { cpu_id })
    &&& thread.owning_ctn == ctn && thread.owning_prc == prc
    &&& thread.ctn_depth == process.view_rodata().view().ctn_depth && thread.prc_depth == process.view_rodata().view().depth
}

/// The first section: validates the arguments, locks the cpu, and write-locks its container for the running process's depth,
/// which ends the section with the container lock step. A rejection here records no step and holds no lock.
fn new_container_lock_cpu_and_container(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    va: usize, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, edp_idx: Option<EndpointIdx>,
) -> (ret: Result<NewContainerFirstLocked, RetValueType>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& final(steps).view() == old(steps).view()
            &&& kernel_k_to_kernel_u(*final(krnl)) == kernel_k_to_kernel_u(*old(krnl))
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(krnl).inv()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& final(lctx).no_locks_held()
            &&& !(r is SuccessThreeUsize || r is Success)
            &&& range == 0 || range > usize::MAX / 4096 || range > (usize::MAX - 9) / 3 || !spec_va_4k_valid(va) || transfer_cpu_id >= NUM_CPUS
                || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range) || process_quota_4k > funding_page_count || funding_page_count > usize::MAX - 9 - 3 * range
                || r is CpuIdle || r is ErrorContainerKilled || r is ErrorContainerLockOrderConflict
            &&& r == new_container_syscall_result(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx)
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(*old(krnl)), new_u: final(steps).view().last().new_u })
            &&& container_lock_step_pre(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
            &&& container_lock_step(kernel_k_to_kernel_u(*old(krnl)), final(steps).view().last().new_u, cpu_id)
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& e.source_range == spec_va_range_4k(va, range)
            &&& e.source_range.wf()
            &&& new_container_first_section_passed(*old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, e.parent_ctn_ptr, e.parent_prc_ptr, e.current_thrd_ptr)
            &&& new_container_second_section_start(*final(krnl), *final(lctx), cpu_id, e.parent_ctn_ptr, e.parent_prc_ptr, e.current_thrd_ptr, e.cpu_lock_perm.view(), e.ctn_lock_perm.view())
        }),
{
    hide(Set::is_empty);
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if range == 0 || range > usize::MAX / 4096usize || range > (usize::MAX - 9usize) / 3usize || !va_4k_valid(va) || transfer_cpu_id >= NUM_CPUS {
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_unchanged(&*krnl, &*lctx);
        }
        return Err(RetValueType::Error);
    }
    let span = range * 4096usize;
    if va >= usize::MAX - span || !va_4k_range_valid(va, range) {
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_unchanged(&*krnl, &*lctx);
        }
        return Err(RetValueType::Error);
    }
    let source_range = VaRange4k::new(va, range);
    if process_quota_4k > funding_page_count || funding_page_count > usize::MAX - 9 - 3 * range {
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx); steps.end_kernel_step_unchanged(&*krnl, &*lctx);
        }
        return Err(RetValueType::Error);
    }
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        proof {
            new_container_result_from_k(old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx, RetValueType::CpuIdle);
        }
        return Err(RetValueType::CpuIdle);
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let parent_ctn_ptr = cpu.owning_container();
    let parent_prc_ptr = cpu.current_process().unwrap();
    let current_thrd_ptr = cpu.current_thread().unwrap();
    proof {
        assert(krnl.ctn_mp.dom().contains(parent_ctn_ptr) && krnl.ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth == krnl.cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth) by {
            container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
        };
        assert({
            &&& krnl.prc_mp.dom().contains(parent_prc_ptr)
            &&& krnl.prc_mp.spec_index(parent_prc_ptr).view_rodata().view().owning_ctn == parent_ctn_ptr
            &&& !krnl.prc_mp.spec_index(parent_prc_ptr).view().zombie
            &&& krnl.prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth == krnl.cpu_arr.spec_index(cpu_id).view().view().view().prc_depth
        }) by { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, parent_prc_ptr); };
        assert({
            &&& krnl.thrd_mp.dom().contains(current_thrd_ptr)
            &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr
            &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr
        }) by {
            thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, current_thrd_ptr);
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, parent_prc_ptr);
        };
    }
    let requested = LockOwnerId::Some(krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm)).process_depth());
    let container_res = wlock_own_container_and_end_step(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, parent_ctn_ptr, requested);
    let Tracked(container_lock_perm) = match container_res {
        DynamicWLockResult::Acquired(perm) => perm,
        DynamicWLockResult::Killed(_) => {
            krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
            proof {
                steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(parent_ctn_ptr), None, None, None, None, None);
                new_container_result_from_k(old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx, RetValueType::ErrorContainerKilled);
            }
            return Err(RetValueType::ErrorContainerKilled);
        },
        DynamicWLockResult::DepthConflict { .. } => {
            proof { assert(krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(parent_prc_ptr).view().pt_ptr)) by { process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, parent_prc_ptr); }; }
            krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
            proof {
                steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(parent_ctn_ptr), None, None, None, None, None);
                new_container_result_from_k(old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx, RetValueType::ErrorContainerLockOrderConflict);
            }
            return Err(RetValueType::ErrorContainerLockOrderConflict);
        },
    };
    proof {
        assert(source_range == spec_va_range_4k(va, range)) by { source_range.wf_implies_view_index_is_start_plus_offset(); };
        // The cpu kept its view across the container lock step: the second section starts on the same thread, process, and container.
        assert({
            &&& krnl.prc_mp.dom().contains(parent_prc_ptr)
            &&& krnl.prc_mp.spec_index(parent_prc_ptr).view_rodata().view().owning_ctn == parent_ctn_ptr
            &&& !krnl.prc_mp.spec_index(parent_prc_ptr).view().zombie
            &&& krnl.prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth == krnl.cpu_arr.spec_index(cpu_id).view().view().view().prc_depth
            &&& krnl.prc_mp.spec_index(parent_prc_ptr).view_rodata().view().ctn_depth == krnl.ctn_mp.spec_index(parent_ctn_ptr).view_rodata().view().depth
        }) by { process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, parent_prc_ptr); };
        assert({
            &&& krnl.thrd_mp.dom().contains(current_thrd_ptr)
            &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
            &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == parent_ctn_ptr
            &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_prc_ptr
            &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().ctn_depth == krnl.prc_mp.spec_index(parent_prc_ptr).view_rodata().view().ctn_depth
            &&& krnl.thrd_mp.spec_index(current_thrd_ptr).view().prc_depth == krnl.prc_mp.spec_index(parent_prc_ptr).view_rodata().view().depth
        }) by {
            thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, current_thrd_ptr);
            process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(current_thrd_ptr).view().owning_prc, current_thrd_ptr);
        };
        assert(krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == (krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
            cpu_hw_cr3_pcid_needflush_wf_at(krnl.cpu_hw_cr3_pcid, krnl.cpu_arr, krnl.pcid_needflush, krnl.cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
        };
        assert(!krnl.cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); };
    }
    Ok(NewContainerFirstLocked { parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, source_range, cpu_lock_perm: Tracked(cpu_lock_perm), ctn_lock_perm: Tracked(container_lock_perm) })
}

/// The start of the second section: rejects a zombie parent or one at the maximum depth with the release step, then locks the
/// caller's process and thread; otherwise returns the four locks held with the caller's quota and endpoint slot checked. `pre`
/// is the call's entry state.
fn new_container_lock_owners(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    va: usize, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, edp_idx: Option<EndpointIdx>,
    first: NewContainerFirstLocked, Ghost(pre): Ghost<KernelK>,
) -> (ret: Result<NewContainerOwnersLocked, RetValueType>)
    requires
        edp_idx is Some ==> edp_idx_valid(edp_idx->Some_0),
        old(steps).snapshot_k() == *old(krnl),
        new_container_first_section_passed(pre, cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, first.parent_ctn_ptr, first.parent_prc_ptr, first.current_thrd_ptr),
        new_container_second_section_start(*old(krnl), *old(lctx), cpu_id, first.parent_ctn_ptr, first.parent_prc_ptr, first.current_thrd_ptr, first.cpu_lock_perm.view(), first.ctn_lock_perm.view()),
        first.source_range == spec_va_range_4k(va, range),
        first.source_range.wf(),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(*old(krnl)), new_u: kernel_k_to_kernel_u(*final(krnl)) })
            &&& container_release_step_pre(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
            &&& container_release_step(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id)
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(krnl).inv()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& final(lctx).no_locks_held()
            &&& !(r is SuccessThreeUsize || r is Success || r is CpuIdle || r is ErrorContainerKilled || r is ErrorContainerLockOrderConflict)
            &&& r == new_container_syscall_result(kernel_k_to_kernel_u(pre), kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx)
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            &&& *final(steps) == *old(steps)
            &&& e.parent_ctn_ptr == first.parent_ctn_ptr && e.parent_prc_ptr == first.parent_prc_ptr && e.current_thrd_ptr == first.current_thrd_ptr
            &&& e.source_range == spec_va_range_4k(va, range)
            &&& e.source_range.wf()
            &&& 0 < range <= (usize::MAX - 9) / 3 && range <= usize::MAX / 4096 && va_4k_valid(va) && index_valid(NUM_CPUS, transfer_cpu_id)
            &&& va < usize::MAX - range * 4096 && va_4k_range_valid(va, range)
            &&& process_quota_4k <= funding_page_count && funding_page_count <= usize::MAX - 9 - 3 * range
            &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ctn_mp: final(krnl).ctn_mp, prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) })
            &&& final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
            &&& final(krnl).cpu_op == old(krnl).cpu_op
            &&& final(krnl).ctn_mp.unchanged_except(&old(krnl).ctn_mp, e.parent_ctn_ptr)
            &&& final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, e.parent_prc_ptr)
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, e.current_thrd_ptr)
            &&& old(krnl).cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)
            &&& old(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).wlocked_by_thread(cpu_id)
            &&& old(krnl).prc_mp.spec_index(e.parent_prc_ptr).locking_thread() is None
            &&& old(krnl).thrd_mp.spec_index(e.current_thrd_ptr).locking_thread() is None
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view()
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view() == old(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view()
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_ghost() == old(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_ghost()
            &&& final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view() == old(krnl).prc_mp.spec_index(e.parent_prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(e.parent_prc_ptr).view_rodata()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view() == old(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view()
            &&& final(krnl).inv()
            &&& final(lctx).lock_phase() is Acquire
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl))
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(e.current_thrd_ptr)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == e.parent_ctn_ptr
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(e.parent_prc_ptr)
            &&& !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() && !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)
            &&& final(lctx).page_lock_map().dom().is_empty() && final(lctx).endpoint_lock_map().dom().is_empty() && final(lctx).pagetable_lock_map().dom().is_empty() && final(lctx).pagetable_window_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty() && final(lctx).pcid_allocator_lock_map().dom().is_empty() && final(lctx).cpu_set_lock_map().dom().is_empty()
            &&& final(lctx).iommu_table_lock_map().dom().is_empty() && final(lctx).iommu_root_table_lock_map().dom().is_empty() && final(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
            &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k) && final(lctx).holds_no_allocator_locks(PageSize::SZ2m) && final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= set![e.parent_ctn_ptr]
            &&& final(lctx).process_lock_map().dom() =~= set![e.parent_prc_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.current_thrd_ptr]
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& e.cpu_lock_perm.view().state() is WriteLock
            &&& e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.cpu_lock_perm.view().token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
            &&& final(krnl).ctn_mp.dom().contains(e.parent_ctn_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).container_lock_map(), e.parent_ctn_ptr, TypedLockMode::Write)
            &&& !final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).being_killed()
            &&& !old(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).being_killed()
            &&& !final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view().zombie
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view_rodata().view().depth))
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata().view().cpu_set == e.parent_cpu_set
            &&& !final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_ghost().owned_prcs.view().is_empty()
            &&& e.ctn_lock_perm.view().state() is WriteLock
            &&& e.ctn_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.ctn_lock_perm.view().token() == final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).prc_mp.dom().contains(e.parent_prc_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.parent_prc_ptr, TypedLockMode::Write)
            &&& !final(krnl).prc_mp.spec_index(e.parent_prc_ptr).being_killed()
            &&& !old(krnl).prc_mp.spec_index(e.parent_prc_ptr).being_killed()
            &&& final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view_rodata().view().owning_ctn == e.parent_ctn_ptr
            &&& (final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view().state.view() is Running || final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view().state.view() is Zombie)
            &&& !old(krnl).prc_mp.spec_index(e.parent_prc_ptr).view().zombie
            &&& e.prc_lock_perm.view().state() is WriteLock
            &&& e.prc_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.prc_lock_perm.view().token() == final(krnl).prc_mp.spec_index(e.parent_prc_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).thrd_mp.dom().contains(e.current_thrd_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.current_thrd_ptr, TypedLockMode::Write)
            &&& !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).being_killed()
            &&& !old(krnl).thrd_mp.spec_index(e.current_thrd_ptr).being_killed()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().owning_ctn == e.parent_ctn_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().owning_prc == e.parent_prc_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().prc_pt_ptr == e.source_pt_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: cpu_id })
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().temp_alloc_empty()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().reserved_pcid.view() is None
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().syscall_progress.view() is None
            &&& !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().exited.view()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().free_quota_pending_empty()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().quota_4k >= 9 + funding_page_count + 3 * range
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().quota_2m >= 2
            &&& edp_idx is Some ==> old(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().edp_descriptors.wf()
            &&& edp_idx is Some ==> e.edp_ptr is Some && e.edp_ptr == final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx->Some_0)
            &&& edp_idx is None ==> e.edp_ptr is None
            &&& e.thrd_lock_perm.view().state() is WriteLock
            &&& e.thrd_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.thrd_lock_perm.view().token() == final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).locking_thread()->Write_lock_id
        }),
{
    hide(Set::is_empty);
    let NewContainerFirstLocked { parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, source_range, cpu_lock_perm, ctn_lock_perm } = first;
    let Tracked(cpu_lock_perm) = cpu_lock_perm;
    let Tracked(container_lock_perm) = ctn_lock_perm;
    proof {
        kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl);
        assert(!krnl.ctn_mp.spec_index(parent_ctn_ptr).view_ghost().owned_prcs.view().is_empty()) by { container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, parent_prc_ptr); };
        container_objects_wf_implies_map_perms_wf(krnl.ctn_mp); container_objects_wf_at(krnl.ctn_mp, parent_ctn_ptr);
    }
    let parent_container = krnl.ctn_mp.borrow_typed(parent_ctn_ptr, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(&container_lock_perm));
    let parent_zombie = parent_container.zombie;
    let parent_depth = krnl.ctn_mp.borrow_rodata(parent_ctn_ptr).borrow().depth;
    let parent_cpu_set = krnl.ctn_mp.borrow_rodata(parent_ctn_ptr).borrow().cpu_set;
    if parent_zombie || parent_depth >= MAX_CONTAINER_TREE_DEPTH {
        let error = if parent_zombie { RetValueType::ErrorContainerZombie } else { RetValueType::Error };
        krnl.wunlock_container(parent_ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, parent_ctn_ptr);
            new_container_result_after_lock_from_k(&pre, old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx,
                parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, error);
        }
        return Err(error);
    }
    new_container_lock_process_and_thread(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx, source_range,
        parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, parent_cpu_set, Tracked(cpu_lock_perm), Tracked(container_lock_perm), Ghost(pre),
    )
}

/// Takes the owner locks from `new_container_lock_owners`, then locks the optional endpoint, source pagetable, and cpu set,
/// rejecting every failing check with all locks released and no step taken (the body records the stutter trace); otherwise the
/// locks are returned held with exactly the state `commit_new_container` requires, and the syscall result is pinned to Success.
fn new_container_lock_entry(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    va: usize, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, edp_idx: Option<EndpointIdx>,
    first: NewContainerFirstLocked, Ghost(pre): Ghost<KernelK>,
) -> (ret: Result<NewContainerEntryLocked, RetValueType>)
    requires
        edp_idx is Some ==> edp_idx_valid(edp_idx->Some_0),
        old(steps).snapshot_k() == *old(krnl),
        new_container_first_section_passed(pre, cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, first.parent_ctn_ptr, first.parent_prc_ptr, first.current_thrd_ptr),
        new_container_second_section_start(*old(krnl), *old(lctx), cpu_id, first.parent_ctn_ptr, first.parent_prc_ptr, first.current_thrd_ptr, first.cpu_lock_perm.view(), first.ctn_lock_perm.view()),
        first.source_range == spec_va_range_4k(va, range),
        first.source_range.wf(),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(*old(krnl)), new_u: kernel_k_to_kernel_u(*final(krnl)) })
            &&& container_release_step_pre(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
            &&& container_release_step(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id)
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(krnl).inv()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& final(lctx).no_locks_held()
            &&& !(r is SuccessThreeUsize || r is Success || r is CpuIdle || r is ErrorContainerKilled || r is ErrorContainerLockOrderConflict)
            &&& r == new_container_syscall_result(kernel_k_to_kernel_u(pre), kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx)
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            &&& *final(steps) == *old(steps)
            &&& e.source_range == spec_va_range_4k(va, range)
            &&& new_container_syscall_result(kernel_k_to_kernel_u(pre), kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx) is Success
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ctn_mp: final(krnl).ctn_mp, prc_mp: final(krnl).prc_mp,
                thrd_mp: final(krnl).thrd_mp, edp_mp: final(krnl).edp_mp, pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, cpu_set_mp: final(krnl).cpu_set_mp, ..*old(krnl) })
            &&& (e.edp_ptr is Some) == (edp_idx is Some)
            &&& edp_idx is Some ==> e.edp_slot == edp_idx->Some_0
            &&& edp_idx is Some ==> old(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().edp_descriptors.wf()
            &&& edp_idx is Some ==> e.edp_ptr == old(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().edp_descriptors.spec_index(edp_idx->Some_0)
            &&& e.edp_ptr is Some ==> old(krnl).edp_mp.spec_index(e.edp_ptr->Some_0).locking_thread() is None
            &&& match e.edp_ptr { Some(p) => final(krnl).edp_mp.unchanged_except(&old(krnl).edp_mp, p), None => final(krnl).edp_mp == old(krnl).edp_mp }
            &&& final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
            &&& final(krnl).cpu_op == old(krnl).cpu_op
            &&& final(krnl).ctn_mp.unchanged_except(&old(krnl).ctn_mp, e.parent_ctn_ptr)
            &&& final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, e.parent_prc_ptr)
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, e.current_thrd_ptr)
            &&& final(krnl).pt_mp.unchanged_except(&old(krnl).pt_mp, e.source_pt_ptr)
            &&& final(krnl).pt_lower.view() =~= old(krnl).pt_lower.view().insert(e.source_pt_ptr, final(krnl).pt_lower.view().spec_index(e.source_pt_ptr))
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), e.source_pt_ptr).lower.pt_window_locks
                == pagetable_window_locks_after_locking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), e.source_pt_ptr).lower.pt_window_locks, e.source_range, cpu_id)
            &&& pagetable_range_windows_unlocked(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), e.source_pt_ptr).lower.pt_window_locks, e.source_range)
            &&& old(krnl).cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id)
            &&& old(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).wlocked_by_thread(cpu_id)
            &&& e.parent_ctn_ptr == first.parent_ctn_ptr && e.parent_prc_ptr == first.parent_prc_ptr && e.current_thrd_ptr == first.current_thrd_ptr
            &&& old(krnl).prc_mp.spec_index(e.parent_prc_ptr).locking_thread() is None
            &&& old(krnl).thrd_mp.spec_index(e.current_thrd_ptr).locking_thread() is None
            &&& !(old(krnl).pt_mp.spec_index(e.source_pt_ptr).locking_thread() is Write)
            &&& final(krnl).pt_mp.spec_index(e.source_pt_ptr).lock_state_u() == old(krnl).pt_mp.spec_index(e.source_pt_ptr).lock_state_u().with_reader(cpu_id)
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(e.current_thrd_ptr)
            &&& final(krnl).pt_mp.spec_index(e.source_pt_ptr).view() == old(krnl).pt_mp.spec_index(e.source_pt_ptr).view()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), e.source_pt_ptr).wf()
            &&& final(krnl).inv()
            &&& final(lctx).lock_phase() is Acquire
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl))
            &&& kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp)
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &KernelK { cpu_set_mp: old(krnl).cpu_set_mp, ..*final(krnl) })
            &&& final(krnl).cpu_set_mp.unchanged_except(&old(krnl).cpu_set_mp, e.parent_cpu_set)
            &&& old(krnl).cpu_set_mp.spec_index(e.parent_cpu_set).locking_thread() is None
            &&& !old(krnl).cpu_set_mp.spec_index(e.parent_cpu_set).being_killed() && !final(krnl).cpu_set_mp.spec_index(e.parent_cpu_set).being_killed()
            &&& cpu_id == final(lctx).cpu_id()
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)
            &&& process_quota_4k <= funding_page_count
            &&& funding_page_count <= usize::MAX - 9 - 3 * e.source_range.len
            &&& e.source_range.wf()
            &&& e.source_range.len > 0
            &&& e.source_range.len <= (usize::MAX - 9) / 3
            &&& index_valid(NUM_CPUS, transfer_cpu_id)
            &&& final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off
            &&& final(krnl).cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == e.parent_ctn_ptr
            &&& transfer_cpu_id != cpu_id
            &&& final(krnl).cpu_set_mp.dom().contains(e.parent_cpu_set)
            &&& final(krnl).cpu_set_mp.spec_index(e.parent_cpu_set).view().owned_cpus.off_view().contains(transfer_cpu_id)
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata().view().cpu_set == e.parent_cpu_set
            &&& typed_lock_map_contains_mode(final(lctx).cpu_set_lock_map(), e.parent_cpu_set, TypedLockMode::Write)
            &&& e.cpu_set_lock_perm.view().state() is WriteLock
            &&& e.cpu_set_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.cpu_set_lock_perm.view().token() == final(krnl).cpu_set_mp.spec_index(e.parent_cpu_set).locking_thread()->Write_lock_id
            &&& final(krnl).pt_mp.spec_index(e.source_pt_ptr).view().higher.kernel_l4_end <= spec_v2l4index(e.source_range.start)
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= set![e.parent_ctn_ptr]
            &&& final(lctx).process_lock_map().dom() =~= set![e.parent_prc_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.current_thrd_ptr]
            &&& e.edp_ptr is None ==> final(lctx).endpoint_lock_map().dom().is_empty()
            &&& e.edp_ptr is Some ==> {
                let edp_ptr = e.edp_ptr->Some_0;
                &&& edp_idx_valid(e.edp_slot)
                &&& final(lctx).endpoint_lock_map().dom() =~= set![edp_ptr]
                &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().edp_descriptors.wf()
                &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().edp_descriptors.spec_index(e.edp_slot) == e.edp_ptr
                &&& final(krnl).edp_mp.dom().contains(edp_ptr)
                &&& final(krnl).edp_mp.spec_index(edp_ptr).is_init()
                &&& typed_lock_map_contains_mode(final(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write)
                &&& !final(krnl).edp_mp.spec_index(edp_ptr).being_killed()
                &&& final(krnl).edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((e.current_thrd_ptr, e.edp_slot))
                &&& e.edp_lock_perm.view() is Some
                &&& e.edp_lock_perm.view()->Some_0.state() is WriteLock
                &&& e.edp_lock_perm.view()->Some_0.thread_id() == final(lctx).thread_id()
                &&& e.edp_lock_perm.view()->Some_0.token() == final(krnl).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id
            }
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
            &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
            &&& final(lctx).cpu_set_lock_map().dom() =~= set![e.parent_cpu_set]
            &&& final(lctx).pagetable_lock_map().dom() =~= set![e.source_pt_ptr]
            &&& final(lctx).iommu_table_lock_map().dom().is_empty()
            &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
            &&& held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR)
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == e.parent_ctn_ptr
            &&& e.cpu_lock_perm.view().state() is WriteLock
            &&& e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.cpu_lock_perm.view().token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
            &&& final(krnl).ctn_mp.dom().contains(e.parent_ctn_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).container_lock_map(), e.parent_ctn_ptr, TypedLockMode::Write)
            &&& !final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).being_killed()
            &&& !final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view().zombie
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view_rodata().view().depth))
            &&& final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).view_rodata().view().depth < MAX_CONTAINER_TREE_DEPTH
            &&& e.ctn_lock_perm.view().state() is WriteLock
            &&& e.ctn_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.ctn_lock_perm.view().token() == final(krnl).ctn_mp.spec_index(e.parent_ctn_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).prc_mp.dom().contains(e.parent_prc_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.parent_prc_ptr, TypedLockMode::Write)
            &&& !final(krnl).prc_mp.spec_index(e.parent_prc_ptr).being_killed()
            &&& final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view_rodata().view().owning_ctn == e.parent_ctn_ptr
            &&& (final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view().state.view() is Running || final(krnl).prc_mp.spec_index(e.parent_prc_ptr).view().state.view() is Zombie)
            &&& e.prc_lock_perm.view().state() is WriteLock
            &&& e.prc_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.prc_lock_perm.view().token() == final(krnl).prc_mp.spec_index(e.parent_prc_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).thrd_mp.dom().contains(e.current_thrd_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.current_thrd_ptr, TypedLockMode::Write)
            &&& !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).being_killed()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().owning_ctn == e.parent_ctn_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().owning_prc == e.parent_prc_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().prc_pt_ptr == e.source_pt_ptr
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id: cpu_id })
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().temp_alloc_empty()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().reserved_pcid.view() is None
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().syscall_progress.view() is None
            &&& !final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().exited.view()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().free_quota_pending_empty()
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().quota_4k >= 9 + funding_page_count + 3 * e.source_range.len
            &&& final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).view().quota_2m >= 2
            &&& e.thrd_lock_perm.view().state() is WriteLock
            &&& e.thrd_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& e.thrd_lock_perm.view().token() == final(krnl).thrd_mp.spec_index(e.current_thrd_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).pt_mp.dom().contains(e.source_pt_ptr)
            &&& typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), e.source_pt_ptr, TypedLockMode::Read)
            &&& e.source_pt_lock_perm.view().state() is ReadLock
            &&& e.source_pt_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& final(krnl).pt_mp.spec_index(e.source_pt_ptr).locking_thread() is Read
            &&& final(krnl).pt_mp.spec_index(e.source_pt_ptr).locking_thread()->Read_reader_mp.contains_pair(final(lctx).thread_id(), e.source_pt_lock_perm.view().token())
        }),
        ret is Ok ==> forall|j: int| #![trigger ret->Ok_0.source_range.view().spec_index(j)] 0 <= j < ret->Ok_0.source_range.len ==> {
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).mapping_4k().dom().contains(ret->Ok_0.source_range.view().spec_index(j))
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).mapping_4k().spec_index(ret->Ok_0.source_range.view().spec_index(j)).present
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).mapping_4k().spec_index(ret->Ok_0.source_range.view().spec_index(j)).is_io
        },
        ret is Ok ==> forall|w: WindowVa| #![trigger va_range_2m_windows(ret->Ok_0.source_range).contains(w)]
            va_range_2m_windows(ret->Ok_0.source_range).contains(w)
                && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                ==> ret->Ok_0.source_window_perms.view().dom().contains(w),
        ret is Ok ==> forall|w: WindowVa| #![trigger ret->Ok_0.source_window_perms.view().dom().contains(w)] ret->Ok_0.source_window_perms.view().dom().contains(w) ==> {
            &&& va_range_2m_windows(ret->Ok_0.source_range).contains(w)
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (ret->Ok_0.source_pt_ptr, w), TypedLockMode::Write)
            &&& ret->Ok_0.source_window_perms.view().index(w).state() is WriteLock
            &&& ret->Ok_0.source_window_perms.view().index(w).thread_id() == final(lctx).thread_id()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).lower.l2_locking_thread(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(),
                ret->Ok_0.source_pt_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: ret->Ok_0.source_window_perms.view().index(w).thread_id(), lock_id: ret->Ok_0.source_window_perms.view().index(w).token() })
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).window_leaves_present(w)
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).lower.window_stale_cpus.dom().contains((whole_pagetable(final(krnl).pt_mp,
                final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).lower.l2_entry_hides_l1(
                whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pt_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
        },
        ret is Ok ==> forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == ret->Ok_0.source_pt_ptr && ret->Ok_0.source_window_perms.view().dom().contains(w)),
{
    // The owners' error is the match value, not an early return: a return here adds one more copy of the `ret is Ok`
    // postcondition block at this exit and makes the query's cost depend on the solver's assertion order.
    match new_container_lock_owners(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx, first, Ghost(pre),
    ) {
        Err(error) => Err(error),
        Ok(owners) => {
            let NewContainerOwnersLocked {
                parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, source_pt_ptr: source_pagetable_ptr, parent_cpu_set, source_range, edp_ptr: endpoint_option,
                cpu_lock_perm, ctn_lock_perm: container_lock_perm, prc_lock_perm: process_lock_perm, thrd_lock_perm: thread_lock_perm,
            } = owners;
            let edp_ptr = match endpoint_option { Some(ptr) => ptr, None => 0 };
            let tracked mut endpoint_lock_perm_opt: Option<LockPerm> = None;
            if edp_idx.is_some() {
                proof {
                    assert(krnl.edp_mp.dom().contains(edp_ptr) && krnl.edp_mp.spec_index(edp_ptr).view().owning_thrds.view().contains((current_thrd_ptr, edp_idx->Some_0))) by {
                        thread_endpoint_descriptors_wf_thread_at(krnl.thrd_mp, krnl.edp_mp, current_thrd_ptr, edp_idx->Some_0);
                    };
                }
                let Tracked(endpoint_lock_perm) = krnl.wlock_endpoint(edp_ptr, Tracked(&mut *lctx));
                proof { endpoint_lock_perm_opt = Some(endpoint_lock_perm); }
            }
            proof {
                assert({
                    &&& krnl.pt_mp.dom().contains(source_pagetable_ptr)
                    &&& !lctx.pagetable_lock_map().dom().contains(source_pagetable_ptr)
                    &&& krnl.prc_mp.spec_index(parent_prc_ptr).view().pt_ptr == source_pagetable_ptr
                }) by { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, current_thrd_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, parent_prc_ptr); };
            }
            proof {
                pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, source_pagetable_ptr);
                krnl.pt_mp.typed_lock_map_aligned_locked_at(lctx.pagetable_lock_map(), lctx.thread_id(), source_pagetable_ptr);
            }
            let Tracked(source_pagetable_lock_perm) = krnl.rlock_pagetable(cpu_id, source_pagetable_ptr, Tracked(&mut *lctx));
            proof { pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, source_pagetable_ptr); }
            let (l4_ok, source_ready, source_window_perms) = new_container_lock_source_windows(krnl, Tracked(&mut *lctx), source_pagetable_ptr, &source_range, Tracked(&source_pagetable_lock_perm));
            let Tracked(source_window_perms) = source_window_perms;
            proof {
                assert(krnl.cpu_set_mp.dom().contains(parent_cpu_set)) by { container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, parent_ctn_ptr); };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
                // The caller's thread lives in the parent container, so its cpu set is not marked.
                assert(!krnl.cpu_set_mp.spec_index(parent_cpu_set).being_killed()) by {
                    container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, parent_ctn_ptr);
                    cpu_set_kill_mark_wf_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.prc_mp, parent_cpu_set);
                };
            }
            let ghost cpu_set_unlocked_k = *krnl;
            let Tracked(cpu_set_lock_perm) = krnl.wlock_cpu_set(parent_cpu_set, Tracked(&mut *lctx));
            let parent_set = krnl.cpu_set_mp.borrow_typed(parent_cpu_set, Ghost(lctx.cpu_set_lock_map()), Tracked(&*lctx), Tracked(&cpu_set_lock_perm));
            let transfer_cpu_owned = parent_set.owned_cpus.contains(transfer_cpu_id);
            let transfer_cpu_off = parent_set.owned_cpus.is_off(transfer_cpu_id);
            proof { assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; }; }
            if !source_ready || !transfer_cpu_owned || !transfer_cpu_off {
                let error = if !source_ready { RetValueType::Error } else if !transfer_cpu_owned { RetValueType::ErrorIpcCpuOwnerMismatch } else { RetValueType::ErrorIpcCpuNotOff };
                proof {
                    assert(new_container_syscall_result(kernel_k_to_kernel_u(pre), kernel_k_to_kernel_u(*old(krnl)),
                        cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx) == error) by {
                        container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, transfer_cpu_id); container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, parent_ctn_ptr, transfer_cpu_id);
                        new_container_result_after_lock_from_k(&pre, old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx,
                            parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, error);
                    };
                }
                new_container_release_entry_locks(
                    krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, source_pagetable_ptr, parent_cpu_set,
                    endpoint_option, &source_range, l4_ok, Ghost(cpu_set_unlocked_k), cpu_lock_perm, container_lock_perm, process_lock_perm, thread_lock_perm,
                    Tracked(source_pagetable_lock_perm), Tracked(cpu_set_lock_perm), Tracked(endpoint_lock_perm_opt), Tracked(source_window_perms),
                );
                Err(error)
            } else {
                proof {
                    assert(krnl.cpu_arr.spec_index(transfer_cpu_id).view().view().view().state is Off
                        && krnl.cpu_arr.spec_index(transfer_cpu_id).view().view().view().owning_ctn == parent_ctn_ptr) by { container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, parent_ctn_ptr, transfer_cpu_id); };
                    new_container_result_after_lock_from_k(&pre, old(krnl), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx,
                        parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, RetValueType::Success);
                    pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable_ptr);
                }
                let (endpoint, endpoint_slot) = match edp_idx { Some(index) => (Some(edp_ptr), index), None => (None, 0) };
                Ok(NewContainerEntryLocked {
                    parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, source_pt_ptr: source_pagetable_ptr, parent_cpu_set, source_range, edp_ptr: endpoint, edp_slot: endpoint_slot,
                    cpu_lock_perm, ctn_lock_perm: container_lock_perm, prc_lock_perm: process_lock_perm,
                    thrd_lock_perm: thread_lock_perm, source_pt_lock_perm: Tracked(source_pagetable_lock_perm), cpu_set_lock_perm: Tracked(cpu_set_lock_perm),
                    edp_lock_perm: Tracked(endpoint_lock_perm_opt), source_window_perms: Tracked(source_window_perms),
                })
            }
        },
    }
}

/// Shared body of the container-creation syscalls: `edp_idx` seeds the child's root thread.
fn syscall_new_container_shared_body(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    va: usize, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, edp_idx: Option<EndpointIdx>,
    initial_regs: &Registers, uses_fp: bool,
) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        edp_idx is Some ==> edp_idx_valid(edp_idx->Some_0),
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_container_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
            kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id, va, range,
            funding_page_count, process_quota_4k, transfer_cpu_id, *initial_regs, uses_fp, edp_idx, ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        ({
            let trace = final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int);
            let result = new_container_syscall_result(kernel_k_to_kernel_u(*old(krnl)), second_section_state(trace, kernel_k_to_kernel_u(*old(krnl))), cpu_id, va, range,
                funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx);
            &&& (ret is SuccessThreeUsize) == (result is Success)
            &&& !(ret is SuccessThreeUsize) ==> ret == result
        }),
{
    let first = match new_container_lock_cpu_and_container(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx) {
        Ok(first) => first,
        Err(ret) => {
            proof {
                new_container_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range,
                    funding_page_count, process_quota_4k, transfer_cpu_id, *initial_regs, uses_fp, edp_idx, ret);
            }
            return ret;
        },
    };
    let ghost mid = *krnl;
    let ghost locked_steps = steps.view();
    let entry = match new_container_lock_entry(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx, first,
        Ghost(*old(krnl))) {
        Ok(entry) => entry,
        Err(ret) => {
            proof {
                assert(steps.view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(*old(krnl)), new_u: locked_steps.last().new_u })
                    .push(KernelStep { old_u: kernel_k_to_kernel_u(mid), new_u: kernel_k_to_kernel_u(*krnl) }));
                new_container_trace_rejected(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)), locked_steps.last().new_u, kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl),
                    cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, *initial_regs, uses_fp, edp_idx, ret);
            }
            return ret;
        },
    };
    let NewContainerEntryLocked {
        parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, source_pt_ptr: source_pagetable_ptr, parent_cpu_set, source_range, edp_ptr: endpoint, edp_slot: endpoint_slot, cpu_lock_perm,
        ctn_lock_perm: container_lock_perm, prc_lock_perm: process_lock_perm, thrd_lock_perm: thread_lock_perm, source_pt_lock_perm: source_pagetable_lock_perm, cpu_set_lock_perm, edp_lock_perm: endpoint_lock_perm, source_window_perms,
    } = entry;
    let (child_ctn_ptr, child_prc_ptr, new_thrd_ptr) = commit_new_container(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, parent_ctn_ptr, parent_prc_ptr, current_thrd_ptr, source_pagetable_ptr,
        &source_range, funding_page_count, process_quota_4k, transfer_cpu_id, parent_cpu_set, endpoint, endpoint_slot, cpu_lock_perm, container_lock_perm,
        process_lock_perm, thread_lock_perm, source_pagetable_lock_perm, cpu_set_lock_perm, endpoint_lock_perm, source_window_perms, initial_regs, uses_fp,
        Ghost(old(steps).view().len() as int), Ghost(kernel_k_to_kernel_u(*old(krnl))),
    );
    let ret = RetValueType::SuccessThreeUsize { value1: child_ctn_ptr, value2: child_prc_ptr, value3: new_thrd_ptr };
    proof {
        let trace = steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int);
        new_container_syscall_trace_from_commit(trace, kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, va, range, funding_page_count,
            process_quota_4k, transfer_cpu_id, *initial_regs, uses_fp, edp_idx, ret);
        assert(trace[1] == steps.view()[locked_steps.len() as int]);
        assert(steps.view()[locked_steps.len() as int].old_u == kernel_k_to_kernel_u(mid));
        assert(new_container_syscall_result(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(mid), cpu_id, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, edp_idx) is Success);
    }
    ret
}

/// Creates a child container of the caller's container whose root thread starts with no endpoint, using floating point when
/// `uses_fp`.
pub fn syscall_new_container(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    va: usize, len: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, initial_regs: &Registers, uses_fp: bool,
) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_container_syscall_spec(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)),
            final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, *initial_regs, uses_fp, None, ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
{
    syscall_new_container_shared_body(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, None, initial_regs, uses_fp)
}

/// Creates a child container of the caller's container whose root thread holds, in descriptor 0, the
/// endpoint of the caller's descriptor `edp_idx`.
pub fn syscall_new_container_with_endpoint(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    va: usize, len: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: CpuId, edp_idx: EndpointIdx,
    initial_regs: &Registers, uses_fp: bool,
) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
        edp_idx_valid(edp_idx),
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_container_syscall_spec(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)),
            final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, *initial_regs, uses_fp, Some(edp_idx), ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
{
    syscall_new_container_shared_body(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, len, funding_page_count, process_quota_4k, transfer_cpu_id, Some(edp_idx), initial_regs, uses_fp)
}
}
