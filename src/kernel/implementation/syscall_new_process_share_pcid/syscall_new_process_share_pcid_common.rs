use vstd::prelude::*;
use crate::*;
#[cfg(feature = "split-crates")]
use veriflat_kernel_core::kernel_u_new_thread_changed;
#[cfg(not(feature = "split-crates"))]
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;
use super::syscall_new_process_share_pcid_helpers::commit_new_process_share_pcid;
use super::syscall_new_process_share_pcid_spec::*;
use super::syscall_new_process_share_pcid_trace::*;
use super::syscall_new_process_share_pcid_lock_helpers::*;

verus! {
/// Exec state handed from the lock-and-check prefix of `syscall_new_process_share_pcid_shared_body` to its commit.
pub(super) struct NewProcessEntryLocked {
    pub container_ptr: RwLockContainerPtr, pub parent_ptr: RwLockProcessPtr, pub current_thread_ptr: RwLockThreadPtr, pub scheduler_ptr: RwLockSchedulerPtr,
    pub allocator_ptr: RwLockPageAllocatorPtr, pub pcid_allocator_ptr: RwLockPcidAllocatorPtr, pub source_pagetable_ptr: RwLockPageTableRoot,
    pub endpoint: Option<RwLockEndpointPtr>, pub endpoint_slot: EndpointIdx, pub pcid: Pcid, pub source_range: VaRange4K,
    pub cpu_lock_perm: Tracked<LockPerm>, pub parent_lock_perm: Tracked<LockPerm>,
    pub current_thread_lock_perm: Tracked<LockPerm>, pub source_pagetable_lock_perm: Tracked<LockPerm>, pub endpoint_lock_perm: Tracked<Option<LockPerm>>,
    pub source_window_perms: Tracked<Map<WindowVa, LockPerm>>,
}

/// Validates and locks the caller and its source range without taking the PCID allocator.
/// The parent remains held until its child is published with the same PCID.
fn new_process_share_pcid_lock_entry(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr,
    range: usize, ep_idx: Option<EndpointIdx>, with_iommu: bool, initial_regs: &Registers,
) -> (ret: Result<NewProcessEntryLocked, RetValueType>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        ep_idx is Some ==> edp_idx_valid(ep_idx->Some_0),
        !with_iommu,
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& new_process_share_pcid_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
                kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id, va, range, *initial_regs, ep_idx, with_iommu, r)
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(krnl).inv()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
            &&& final(lctx).no_locks_held()
            &&& !(r is SuccessPairUsize || r is SuccessThreeUsize)
            &&& !(new_process_share_pcid_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, ep_idx, with_iommu) is Success)
            &&& r == new_process_share_pcid_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, ep_idx, with_iommu)
        }),
        ret is Ok ==> ({
            let x = ret->Ok_0;
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() is Write
            &&& final(krnl).prc_mp.spec_index(x.parent_ptr).locking_thread() is Write
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).locking_thread() is Write
            &&& final(krnl).pt_mp.spec_index(x.source_pagetable_ptr).locking_thread() is Read
            &&& *final(steps) == *old(steps)
            &&& x.source_range == spec_va_range_4k(va, range)
            &&& new_process_share_pcid_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, ep_idx, with_iommu) is Success
            &&& {
                let cpu = old(krnl).cpu_arr.spec_index(cpu_id).value;
                let thread = old(krnl).thrd_mp.spec_index(x.current_thread_ptr);
                let process = old(krnl).prc_mp.spec_index(x.parent_ptr);
                let table = old(krnl).pt_mp.spec_index(x.source_pagetable_ptr);
                let base: usize = if with_iommu { 6 } else { 4 };
                &&& cpu.locking_thread() is None
                &&& cpu.view().view().state is Running
                &&& !cpu.being_killed()
                &&& cpu.view().view().current_thread == Some(x.current_thread_ptr)
                &&& old(krnl).thrd_mp.dom().contains(x.current_thread_ptr)
                &&& thread.locking_thread() is None
                &&& thread.view().syscall_progress.view() is None
                &&& !thread.being_killed()
                &&& thread.view().owning_proc == x.parent_ptr
                &&& thread.view().owning_container == x.container_ptr
                &&& thread.view().quota_4k >= base + 3 * x.source_range.len
                &&& old(krnl).ctn_mp.dom().contains(x.container_ptr)
                &&& old(krnl).ctn_mp.spec_index(x.container_ptr).view_rodata().view().pcid_allocator == x.pcid_allocator_ptr
                &&& old(krnl).prc_mp.dom().contains(x.parent_ptr)
                &&& process.locking_thread() is None
                &&& !process.being_killed()
                &&& !process.view().zombie
                &&& process.view().pagetable == x.source_pagetable_ptr
                &&& old(krnl).pt_mp.dom().contains(x.source_pagetable_ptr)
                &&& !(table.locking_thread() is Write)
                &&& table.view().higher.kernel_l4_end <= spec_v2l4index(x.source_range.start)
                &&& forall|j: int| #![trigger x.source_range.view().spec_index(j)] 0 <= j < x.source_range.len ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), x.source_pagetable_ptr).mapping_4k().dom().contains(x.source_range.view().spec_index(j))
                    && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), x.source_pagetable_ptr).mapping_4k().spec_index(x.source_range.view().spec_index(j)).present
                    && !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), x.source_pagetable_ptr).mapping_4k().spec_index(x.source_range.view().spec_index(j)).is_io
                &&& x.source_range.wf()
                &&& 0 < x.source_range.len <= (usize::MAX - base) / 3
                &&& ep_idx is Some ==> edp_idx_valid(ep_idx->Some_0) && x.endpoint is Some && thread.view().endpoint_descriptors.spec_index(ep_idx->Some_0) == x.endpoint
                &&& x.endpoint is Some ==> old(krnl).ep_mp.dom().contains(x.endpoint->Some_0) && old(krnl).ep_mp.spec_index(x.endpoint->Some_0).locking_thread() is None
            }
            &&& pagetable_range_windows_unlocked(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), x.source_pagetable_ptr).lower.pagetable_window_locks, x.source_range)
            &&& with_iommu ==> x.endpoint is Some
            &&& (x.endpoint is Some) == (ep_idx is Some)
            &&& ep_idx is Some ==> x.endpoint_slot == ep_idx->Some_0
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(x.current_thread_ptr)
            &&& old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container == x.container_ptr
            &&& ep_idx is Some ==> old(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().endpoint_descriptors.wf()
            &&& ep_idx is Some ==> x.endpoint == old(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().endpoint_descriptors.spec_index(ep_idx->Some_0)
            &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp,
                ep_mp: final(krnl).ep_mp, pt_mp: final(krnl).pt_mp, pt_lower: final(krnl).pt_lower, pcid_allc_mp: final(krnl).pcid_allc_mp, ..*old(krnl) })
            &&& final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
            &&& final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
            &&& final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, x.parent_ptr)
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, x.current_thread_ptr)
            &&& final(krnl).pt_mp.unchanged_except(&old(krnl).pt_mp, x.source_pagetable_ptr)
            &&& final(krnl).pt_mp.spec_index(x.source_pagetable_ptr).lock_state_u() == old(krnl).pt_mp.spec_index(x.source_pagetable_ptr).lock_state_u().with_reader(cpu_id)
            &&& final(krnl).pt_lower.view() =~= old(krnl).pt_lower.view().insert(x.source_pagetable_ptr, final(krnl).pt_lower.view().spec_index(x.source_pagetable_ptr))
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), x.source_pagetable_ptr).lower.pagetable_window_locks
                == pagetable_window_locks_after_locking_range(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), x.source_pagetable_ptr).lower.pagetable_window_locks, x.source_range, cpu_id)
            &&& old(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is None
            &&& old(krnl).prc_mp.spec_index(x.parent_ptr).locking_thread() is None
            &&& old(krnl).thrd_mp.spec_index(x.current_thread_ptr).locking_thread() is None
            &&& x.endpoint is Some ==> old(krnl).ep_mp.spec_index(x.endpoint->Some_0).locking_thread() is None
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state == CpuState::Running
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(x.current_thread_ptr)
            &&& !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& match x.endpoint { Some(e) => final(krnl).ep_mp.unchanged_except(&old(krnl).ep_mp, e), None => final(krnl).ep_mp == old(krnl).ep_mp }
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)
            &&& x.source_range.wf()
            &&& x.source_range.len > 0
            &&& x.source_range.len <= (usize::MAX - if with_iommu { 6int } else { 4int }) / 3
            &&& final(krnl).inv()
            &&& final(lctx).kernel_view_locking_state() is Acquire
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl))
            &&& kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, final(krnl).ep_mp)
            &&& final(krnl).irt.view().owners() == old(krnl).irt.view().owners()
            &&& final(krnl).irt.view().iommu_roots() == old(krnl).irt.view().iommu_roots()
            &&& final(krnl).cpu_tlb.view() == old(krnl).cpu_tlb.view()
            &&& final(krnl).iommu_tlb.view() == old(krnl).iommu_tlb.view()
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &KernelK { pcid_allc_mp: old(krnl).pcid_allc_mp, ..*final(krnl) })
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& x.cpu_lock_perm.view().state() is WriteLock
            &&& x.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& x.cpu_lock_perm.view().lock_id() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id
            &&& final(krnl).ctn_mp.dom().contains(x.container_ptr)
            &&& final(krnl).ctn_mp.spec_index(x.container_ptr).view_rodata().view().scheduler == x.scheduler_ptr
            &&& final(krnl).ctn_mp.spec_index(x.container_ptr).view_rodata().view().allocator_ptr_4k == x.allocator_ptr
            &&& final(krnl).ctn_mp.spec_index(x.container_ptr).view_rodata().view().pcid_allocator == x.pcid_allocator_ptr
            &&& final(krnl).pcid_allc_mp.dom().contains(x.pcid_allocator_ptr)
            &&& final(krnl).pcid_allc_mp.unchanged_except(&old(krnl).pcid_allc_mp, x.pcid_allocator_ptr)
            &&& final(krnl).prc_mp.spec_index(x.parent_ptr).view_rodata().view().pcid == x.pcid
            &&& final(krnl).pcid_allc_mp == old(krnl).pcid_allc_mp
            &&& x.pcid == old(krnl).prc_mp.spec_index(x.parent_ptr).view_rodata().view().pcid
            &&& final(krnl).prc_mp.dom().contains(x.parent_ptr)
            &&& final(krnl).prc_mp.spec_index(x.parent_ptr).view_rodata().view().owning_container == x.container_ptr
            &&& !final(krnl).prc_mp.spec_index(x.parent_ptr).view().zombie
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), x.parent_ptr, TypedLockMode::Write)
            &&& !final(krnl).prc_mp.spec_index(x.parent_ptr).being_killed()
            &&& (final(krnl).prc_mp.spec_index(x.parent_ptr).view().state.view() is Running || final(krnl).prc_mp.spec_index(x.parent_ptr).view().state.view() is Zombie)
            &&& x.parent_lock_perm.view().state() is WriteLock
            &&& x.parent_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& x.parent_lock_perm.view().lock_id() == final(krnl).prc_mp.spec_index(x.parent_ptr).locking_thread()->Write_lock_id
            &&& old(krnl).thrd_mp.dom().contains(x.current_thread_ptr)
            &&& old(krnl).prc_mp.dom().contains(x.parent_ptr)
            &&& old(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().owning_proc == x.parent_ptr
            &&& final(krnl).thrd_mp.dom().contains(x.current_thread_ptr)
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().owning_proc == x.parent_ptr
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().owning_container == x.container_ptr
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().proc_pagetable_ptr == x.source_pagetable_ptr
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().state == (ThreadState::RUNNING { cpu_id })
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().quota_4k >= (if with_iommu { 6int } else { 4int }) + 3 * x.source_range.len
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().temp_alloc_clean()
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().reserved_pcid.view() is None
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().syscall_progress.view() is None
            &&& !final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().exited.view()
            &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().free_quota_pending_clean()
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), x.current_thread_ptr, TypedLockMode::Write)
            &&& !final(krnl).thrd_mp.spec_index(x.current_thread_ptr).being_killed()
            &&& x.current_thread_lock_perm.view().state() is WriteLock
            &&& x.current_thread_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& x.current_thread_lock_perm.view().lock_id() == final(krnl).thrd_mp.spec_index(x.current_thread_ptr).locking_thread()->Write_lock_id
            &&& final(krnl).pt_mp.dom().contains(x.source_pagetable_ptr)
            &&& final(krnl).pt_mp.spec_index(x.source_pagetable_ptr).view() == old(krnl).pt_mp.spec_index(x.source_pagetable_ptr).view()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), x.source_pagetable_ptr).wf()
            &&& typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), x.source_pagetable_ptr, TypedLockMode::Read)
            &&& x.source_pagetable_lock_perm.view().state() is ReadLock
            &&& x.source_pagetable_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& final(krnl).pt_mp.spec_index(x.source_pagetable_ptr).locking_thread() is Read
            &&& final(krnl).pt_mp.spec_index(x.source_pagetable_ptr).locking_thread()->Read_reader_map.contains_pair(final(lctx).thread_id(), x.source_pagetable_lock_perm.view().lock_id())
            &&& final(krnl).pt_mp.spec_index(x.source_pagetable_ptr).view().higher.kernel_l4_end <= spec_v2l4index(x.source_range.start)
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ2m)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& forall|held_cpu_id: CpuId| #![trigger final(lctx).cpu_lock_map().dom().contains(held_cpu_id)] final(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(final(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom().is_empty()
            &&& final(lctx).process_lock_map().dom() =~= set![x.parent_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![x.current_thread_ptr]
            &&& x.endpoint is None ==> final(lctx).endpoint_lock_map().dom().is_empty()
            &&& x.endpoint is Some ==> {
                let ep_ptr = x.endpoint->Some_0;
                &&& edp_idx_valid(x.endpoint_slot)
                &&& final(lctx).endpoint_lock_map().dom() =~= set![ep_ptr]
                &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().endpoint_descriptors.wf()
                &&& final(krnl).thrd_mp.spec_index(x.current_thread_ptr).view().endpoint_descriptors.spec_index(x.endpoint_slot) == x.endpoint
                &&& final(krnl).ep_mp.dom().contains(ep_ptr)
                &&& final(krnl).ep_mp.spec_index(ep_ptr).is_init()
                &&& typed_lock_map_contains_mode(final(lctx).endpoint_lock_map(), ep_ptr, TypedLockMode::Write)
                &&& !final(krnl).ep_mp.spec_index(ep_ptr).being_killed()
                &&& final(krnl).ep_mp.spec_index(ep_ptr).view().owning_threads.view().contains((x.current_thread_ptr, x.endpoint_slot))
                &&& x.endpoint_lock_perm.view() is Some
                &&& x.endpoint_lock_perm.view()->Some_0.state() is WriteLock
                &&& x.endpoint_lock_perm.view()->Some_0.thread_id() == final(lctx).thread_id()
                &&& x.endpoint_lock_perm.view()->Some_0.lock_id() == final(krnl).ep_mp.spec_index(ep_ptr).locking_thread()->Write_lock_id
            }
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
            &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
            &&& final(lctx).cpu_set_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_lock_map().dom() =~= set![x.source_pagetable_ptr]
            &&& final(lctx).iommu_table_lock_map().dom().is_empty()
            &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
            &&& final(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
            &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& typed_lock_maps_aligned(final(krnl), final(lctx))
        }),
        ret is Ok ==> forall|j: int| #![trigger ret->Ok_0.source_range.view().spec_index(j)] 0 <= j < ret->Ok_0.source_range.len ==> {
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).mapping_4k().dom().contains(ret->Ok_0.source_range.view().spec_index(j))
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).mapping_4k().spec_index(ret->Ok_0.source_range.view().spec_index(j)).present
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).mapping_4k().spec_index(ret->Ok_0.source_range.view().spec_index(j)).is_io
        },
        ret is Ok ==> forall|w: WindowVa| #![trigger va_range_2m_windows(ret->Ok_0.source_range).contains(w)]
            va_range_2m_windows(ret->Ok_0.source_range).contains(w)
                && whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                ==> ret->Ok_0.source_window_perms.view().dom().contains(w),
        ret is Ok ==> forall|w: WindowVa| #![trigger ret->Ok_0.source_window_perms.view().dom().contains(w)] ret->Ok_0.source_window_perms.view().dom().contains(w) ==> {
            &&& va_range_2m_windows(ret->Ok_0.source_range).contains(w)
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            &&& typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (ret->Ok_0.source_pagetable_ptr, w), TypedLockMode::Write)
            &&& ret->Ok_0.source_window_perms.view().index(w).state() is WriteLock
            &&& ret->Ok_0.source_window_perms.view().index(w).thread_id() == final(lctx).thread_id()
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).lower.l2_owner(whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(),
                ret->Ok_0.source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thread_id: ret->Ok_0.source_window_perms.view().index(w).thread_id(), lock_id: ret->Ok_0.source_window_perms.view().index(w).lock_id() })
            &&& whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).window_leaves_present(w)
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).lower.window_stale_cpus.dom().contains((whole_pagetable(final(krnl).pt_mp,
                final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
            &&& !whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).lower.l2_entry_hides_l1(
                whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret->Ok_0.source_pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
        },
        ret is Ok ==> forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger final(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            final(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == ret->Ok_0.source_pagetable_ptr && ret->Ok_0.source_window_perms.view().dom().contains(w)),
{
    let owner = match new_process_share_pcid_lock_cpu_owner(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, ep_idx, with_iommu, Ghost(*initial_regs)) {
        Ok(owner) => owner,
        Err(ret) => return Err(ret),
    };
    let NewProcessOwnerLocked {
        container_ptr: ctn_ptr, parent_ptr, current_thread_ptr: current_thrd_ptr, scheduler_ptr: sched_ptr, allocator_ptr: allc_ptr, pcid_allocator_ptr: pcid_allc_ptr, source_range, cpu_lock_perm, parent_lock_perm,
        current_thread_lock_perm,
    } = owner;
    let Tracked(cpu_lock_perm) = cpu_lock_perm;
    let Tracked(parent_lock_perm) = parent_lock_perm;
    let Tracked(current_thread_lock_perm) = current_thread_lock_perm;
    let ghost owner_k = *krnl;
    let base_quota: usize = if with_iommu { 6usize } else { 4usize };
    let thread_ref = krnl.thrd_mp.borrow_typed(current_thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&current_thread_lock_perm));
    let endpoint_option = match ep_idx { Some(index) => *thread_ref.endpoint_descriptors.get(index), None => None };
    let source_pagetable_ptr = thread_ref.proc_pagetable_ptr;
    let endpoint_missing = ep_idx.is_some() && endpoint_option.is_none();
    let quota_short = thread_ref.quota_4k < base_quota + 3 * range;
    if endpoint_missing || quota_short {
        let error = if endpoint_missing { RetValueType::Error } else { RetValueType::ErrorNoQuota };
        new_process_share_pcid_unlock_and_stutter(
            krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, parent_ptr, current_thrd_ptr, pcid_allc_ptr, None, None, Tracked(cpu_lock_perm), Tracked(parent_lock_perm),
            Tracked(current_thread_lock_perm), Tracked(None), Tracked(None), Ghost(va), Ghost(range), Ghost(*initial_regs), Ghost(ep_idx),
            Ghost(with_iommu), Ghost(error),
        );
        proof { new_process_share_pcid_result_from_k(old(krnl), cpu_id, va, range, ep_idx, with_iommu, error); }
        return Err(error);
    }
    let ep_ptr = match endpoint_option { Some(ptr) => ptr, None => 0 };
    proof {
        if ep_idx is Some {
            assert(krnl.ep_mp.dom().contains(ep_ptr) && krnl.ep_mp.spec_index(ep_ptr).view().owning_threads.view().contains((current_thrd_ptr, ep_idx->Some_0))) by {
                thread_endpoint_ref_counter_wf_thread_at(krnl.thrd_mp, krnl.ep_mp, current_thrd_ptr, ep_idx->Some_0);
            };
        }
        assert(krnl.pt_mp.dom().contains(source_pagetable_ptr) && krnl.prc_mp.spec_index(parent_ptr).view().pagetable == source_pagetable_ptr) by {
            process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, current_thrd_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, parent_ptr);
        };
    }
    let (endpoint_lock_perm_opt, source_pagetable_lock_perm) = new_process_share_pcid_lock_endpoint_and_source(
        krnl, Tracked(&mut *lctx), cpu_id, parent_ptr, current_thrd_ptr, pcid_allc_ptr, endpoint_option, source_pagetable_ptr,
    );
    let Tracked(endpoint_lock_perm_opt) = endpoint_lock_perm_opt;
    let Tracked(source_pagetable_lock_perm) = source_pagetable_lock_perm;
    let ghost source_k = *krnl;
    let (source_ready, pcid, source_window_perms) = new_process_share_pcid_lock_source_windows(
        krnl, Tracked(&mut *lctx), source_pagetable_ptr, &source_range, Tracked(&source_pagetable_lock_perm), pcid_allc_ptr, current_thrd_ptr, Tracked(&current_thread_lock_perm),
    );
    let Tracked(source_window_perms) = source_window_perms;
    proof { pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable_ptr); }
    if !source_ready {
        let error = RetValueType::Error;
        new_process_share_pcid_unlock_and_stutter(
            krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, parent_ptr, current_thrd_ptr, pcid_allc_ptr, endpoint_option, Some(source_pagetable_ptr),
            Tracked(cpu_lock_perm), Tracked(parent_lock_perm), Tracked(current_thread_lock_perm), Tracked(endpoint_lock_perm_opt),
            Tracked(Some(source_pagetable_lock_perm)), Ghost(va), Ghost(range), Ghost(*initial_regs), Ghost(ep_idx), Ghost(with_iommu), Ghost(error),
        );
        proof { new_process_share_pcid_result_from_k(old(krnl), cpu_id, va, range, ep_idx, with_iommu, error); }
        return Err(error);
    }
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().ep_mp, krnl.ep_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &source_k)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by {
            broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive;
        };
    }
    proof { new_process_share_pcid_result_from_k(old(krnl), cpu_id, va, range, ep_idx, with_iommu, RetValueType::Success); }
    let (endpoint, endpoint_slot) = match ep_idx { Some(index) => (Some(ep_ptr), index), None => (None, 0) };
    Ok(NewProcessEntryLocked {
        container_ptr: ctn_ptr, parent_ptr, current_thread_ptr: current_thrd_ptr, scheduler_ptr: sched_ptr, allocator_ptr: allc_ptr, pcid_allocator_ptr: pcid_allc_ptr, source_pagetable_ptr, endpoint, endpoint_slot, pcid,
        source_range, cpu_lock_perm: Tracked(cpu_lock_perm), parent_lock_perm: Tracked(parent_lock_perm),
        current_thread_lock_perm: Tracked(current_thread_lock_perm), source_pagetable_lock_perm: Tracked(source_pagetable_lock_perm),
        endpoint_lock_perm: Tracked(endpoint_lock_perm_opt), source_window_perms: Tracked(source_window_perms),
    })
}

/// Shared body of the new-process syscalls: `ep_idx` seeds the child thread, `with_iommu` adds an empty IOMMU table.
pub(super) fn syscall_new_process_share_pcid_shared_body(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>,
    cpu_id: CpuId, va: VAddr, range: usize, ep_idx: Option<EndpointIdx>, with_iommu: bool, initial_regs: &Registers) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        ep_idx is Some ==> edp_idx_valid(ep_idx->Some_0),
        !with_iommu,
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_process_share_pcid_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int),
            kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id, va, range, *initial_regs, ep_idx, with_iommu, ret),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        ret is SuccessPairUsize ==> !with_iommu,
        ret is SuccessThreeUsize ==> with_iommu,
        ret is SuccessPairUsize || ret is SuccessThreeUsize ==> {
            let current_thrd_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread->Some_0;
            let ctn_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container;
            let child_ptr = if with_iommu { ret->SuccessThreeUsize_value1 } else { ret->SuccessPairUsize_value1 };
            let thrd_ptr = if with_iommu { ret->SuccessThreeUsize_value3 } else { ret->SuccessPairUsize_value2 };
            let descriptors = old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors;
            let endpoint = if ep_idx is Some { descriptors.spec_index(ep_idx->Some_0) } else { None };
            let source_range = spec_va_range_4k(va, range);
            &&& old(krnl).thrd_mp.dom().contains(current_thrd_ptr)
            &&& old(krnl).prc_mp.dom().contains(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_proc)
            &&& range > 0
            &&& source_range.wf()
            &&& ep_idx is Some ==> descriptors.wf() && endpoint is Some
            &&& with_iommu ==> final(krnl).prc_mp.dom().contains(child_ptr) && final(krnl).prc_mp.spec_index(child_ptr).view().iommu_table == Some(ret->SuccessThreeUsize_value2)
            &&& with_iommu ==> final(krnl).it_mp.dom().contains(ret->SuccessThreeUsize_value2) && final(krnl).it_mp.spec_index(ret->SuccessThreeUsize_value2).view().is_empty()
            &&& final(krnl).prc_mp.dom().contains(child_ptr)
            &&& final(krnl).prc_mp.spec_index(child_ptr).view_rodata().view().pcid == old(krnl).prc_mp.spec_index(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_proc).view_rodata().view().pcid
            &&& final(krnl).thrd_mp.dom().contains(thrd_ptr)
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().state is SCHEDULED
            &&& final(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == child_ptr
            &&& ep_idx is Some ==> final(krnl).thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.wf()
            &&& ep_idx is Some ==> final(krnl).thrd_mp.spec_index(thrd_ptr).view().endpoint_descriptors.spec_index(0) == endpoint
        },
        (ret is SuccessPairUsize || ret is SuccessThreeUsize) == (new_process_share_pcid_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, ep_idx, with_iommu) is Success),
        !(ret is SuccessPairUsize || ret is SuccessThreeUsize) ==> ret == new_process_share_pcid_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, range, ep_idx, with_iommu),
{
    let entry = match new_process_share_pcid_lock_entry(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, ep_idx, with_iommu, initial_regs) {
        Ok(entry) => entry,
        Err(ret) => return ret,
    };
    let NewProcessEntryLocked {
        container_ptr: ctn_ptr, parent_ptr, current_thread_ptr: current_thrd_ptr, scheduler_ptr: sched_ptr, allocator_ptr: allc_ptr, pcid_allocator_ptr: pcid_allc_ptr, source_pagetable_ptr, endpoint, endpoint_slot, pcid,
        source_range, cpu_lock_perm, parent_lock_perm, current_thread_lock_perm, source_pagetable_lock_perm, endpoint_lock_perm,
        source_window_perms,
    } = entry;
        let (child_ptr, thrd_ptr) = commit_new_process_share_pcid(
            krnl, &source_range, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, parent_ptr, current_thrd_ptr, sched_ptr,
            allc_ptr, pcid_allc_ptr, source_pagetable_ptr, endpoint, endpoint_slot, pcid, cpu_lock_perm,
            parent_lock_perm, current_thread_lock_perm, source_pagetable_lock_perm, endpoint_lock_perm, source_window_perms, initial_regs,
        );
        let ret = RetValueType::SuccessPairUsize { value1: child_ptr, value2: thrd_ptr };
        proof { new_process_share_pcid_syscall_trace_from_commit(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, va, range, *initial_regs, ep_idx, with_iommu, ret); }
        ret
}
}
