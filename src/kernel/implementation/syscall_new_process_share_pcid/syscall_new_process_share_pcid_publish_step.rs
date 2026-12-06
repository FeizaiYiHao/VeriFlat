use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_new_process_share_pcid_spec::{new_process_share_pcid_publish_step, new_process_share_pcid_publish_step_pre};
#[cfg(verus_keep_ghost)]
use super::syscall_new_process_share_pcid_trace::new_process_share_pcid_publish_step_pre_from_k;
#[cfg(verus_keep_ghost)]
use super::super::syscall_new_process::syscall_new_process_trace::new_process_publish_step_from_u;

verus! {
/// Records the sharing progress on the caller thread and ends the publish step that added `child_ptr` and released its parent.
pub(super) fn end_new_process_share_pcid_publish_step(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockProcessPtr, child_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr,
    pcid_allc_ptr: RwLockPcidAllocatorPtr, source_pagetable_ptr: RwLockPageTableRoot, target_pagetable_ptr: RwLockPageTableRoot,
    iommu_table: Option<RwLockPageTableRoot>, source_range: &VaRange4K, pcid: Pcid, Tracked(current_thread_lock_perm): Tracked<&LockPerm>,
    Ghost(regs): Ghost<Registers>, Ghost(ep_idx): Ghost<Option<EndpointIdx>>,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        {
            let cpu = old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view();
            let thread = old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr);
            let parent = old(steps).snapshot_k().prc_mp.spec_index(parent_ptr);
            &&& cpu.locking_thread() is Write
            &&& cpu.view().view().current_thread == Some(current_thrd_ptr)
            &&& old(steps).snapshot_k().thrd_mp.dom().contains(current_thrd_ptr)
            &&& thread.locking_thread() is Write
            &&& thread.view().syscall_progress.view() is Some
            &&& thread.view().syscall_progress.view()->Some_0 is NewProcess
            &&& old(steps).snapshot_k().ctn_mp.dom().contains(thread.view().owning_container)
            &&& old(steps).snapshot_k().prc_mp.dom().contains(parent_ptr)
            &&& thread.view().owning_proc == parent_ptr
            &&& parent.locking_thread() is Write
            &&& parent.view_rodata().view().depth < usize::MAX
            &&& !parent.view().zombie
            &&& old(steps).snapshot_k().pt_mp.dom().contains(parent.view().pagetable)
            &&& old(steps).snapshot_k().pt_mp.spec_index(parent.view().pagetable).locking_thread() is Read
        },
        old(steps).snapshot_k().inv(),
        old(krnl).inv(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).kernel_view_locking_state() is Release,
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        *old(krnl) == (KernelK { pg_arr: old(krnl).pg_arr, prc_mp: old(krnl).prc_mp, thrd_mp: old(krnl).thrd_mp, ctn_mp: old(krnl).ctn_mp,
            pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, it_mp: old(krnl).it_mp, pcid_cnt_mp: old(krnl).pcid_cnt_mp, ..old(steps).snapshot_k() }),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(current_thrd_ptr),
        old(steps).snapshot_k().prc_mp.dom().contains(parent_ptr),
        !old(steps).snapshot_k().prc_mp.dom().contains(child_ptr),
        old(krnl).prc_mp.dom() == old(steps).snapshot_k().prc_mp.dom().insert(child_ptr),
        forall|p: RwLockProcessPtr| #![trigger old(krnl).prc_mp.spec_index(p)] old(steps).snapshot_k().prc_mp.dom().contains(p) ==> {
            &&& old(krnl).prc_mp.spec_index(p).view_rodata() == old(steps).snapshot_k().prc_mp.spec_index(p).view_rodata()
            &&& old(krnl).prc_mp.spec_index(p).view().uppertree_seq == old(steps).snapshot_k().prc_mp.spec_index(p).view().uppertree_seq
            &&& old(krnl).prc_mp.spec_index(p).view_ghost().subtree_set.view() == if old(steps).snapshot_k().prc_mp.spec_index(parent_ptr).view().uppertree_seq.view().push(parent_ptr).contains(p) {
                old(steps).snapshot_k().prc_mp.spec_index(p).view_ghost().subtree_set.view().insert(child_ptr)
            } else { old(steps).snapshot_k().prc_mp.spec_index(p).view_ghost().subtree_set.view() }
            &&& old(krnl).prc_mp.spec_index(p).view() == (Process { children: old(krnl).prc_mp.spec_index(p).view().children, ..old(steps).snapshot_k().prc_mp.spec_index(p).view() })
            &&& old(krnl).prc_mp.spec_index(p).view().children.view() == if p == parent_ptr { old(steps).snapshot_k().prc_mp.spec_index(p).view().children.view().push(child_ptr) } else { old(steps).snapshot_k().prc_mp.spec_index(p).view().children.view() }
            &&& old(krnl).prc_mp.spec_index(p).being_killed() == old(steps).snapshot_k().prc_mp.spec_index(p).being_killed()
            &&& if p == parent_ptr { old(krnl).prc_mp.spec_index(p).locking_thread() is None } else { old(krnl).prc_mp.spec_index(p).locking_thread() == old(steps).snapshot_k().prc_mp.spec_index(p).locking_thread() }
        },
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), child_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(child_ptr).being_killed(),
        !old(krnl).prc_mp.spec_index(child_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(child_ptr).view().pagetable == target_pagetable_ptr,
        old(krnl).prc_mp.spec_index(child_ptr).view().iommu_table == iommu_table,
        old(krnl).prc_mp.spec_index(child_ptr).view().quota_4k == 0,
        old(krnl).prc_mp.spec_index(child_ptr).view().quota_2m == 0,
        old(krnl).prc_mp.spec_index(child_ptr).view().quota_1g == 0,
        old(krnl).prc_mp.spec_index(child_ptr).view_rodata().view().parent == Some(parent_ptr),
        old(krnl).prc_mp.spec_index(child_ptr).view_rodata().view().owning_container == ctn_ptr,
        old(krnl).prc_mp.spec_index(child_ptr).view_rodata().view().depth == old(steps).snapshot_k().prc_mp.spec_index(parent_ptr).view_rodata().view().depth + 1,
        old(krnl).prc_mp.spec_index(child_ptr).view_rodata().view().pcid == pcid,
        old(krnl).prc_mp.spec_index(child_ptr).view().children.view() == Seq::<RwLockProcessPtr>::empty(),
        old(krnl).prc_mp.spec_index(child_ptr).view().owned_threads.view() == Seq::<RwLockThreadPtr>::empty(),
        old(krnl).prc_mp.spec_index(child_ptr).view().uppertree_seq.view() == old(steps).snapshot_k().prc_mp.spec_index(parent_ptr).view().uppertree_seq.view().push(parent_ptr),
        old(krnl).prc_mp.spec_index(child_ptr).view_ghost().subtree_set.view().is_empty(),
        old(steps).snapshot_k().thrd_mp.dom().contains(current_thrd_ptr),
        old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().owning_proc == parent_ptr,
        old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().owning_container == ctn_ptr,
        old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()
            == Some(SyscallProgress::NewProcess(NewProcessProgress { range: *source_range, regs, endpoint_index: ep_idx, with_iommu: iommu_table is Some, pcid, child: None })),
        old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= if iommu_table is Some { 5usize } else { 3usize },
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()
            == Some(SyscallProgress::NewProcess(NewProcessProgress { range: *source_range, regs, endpoint_index: ep_idx, with_iommu: iommu_table is Some, pcid, child: None })),
        kernel_thread_quota_4k_changed(&old(steps).snapshot_k(), old(krnl), current_thrd_ptr, if iommu_table is Some { -5 } else { -3 }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread() == old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).locking_thread(),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(steps).snapshot_k().ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.unchanged_except(&old(steps).snapshot_k().ctn_mp, ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_rodata(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost() == (ContainerGhost { owned_processes: old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes, ..old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_ghost() }),
        old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread() == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).locking_thread(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).control() == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).control(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view() == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).view(),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes.view() == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes.view().insert(child_ptr),
        old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allocator == pcid_allc_ptr,
        old(krnl).pcid_allc_mp == old(steps).snapshot_k().pcid_allc_mp,
        old(steps).snapshot_k().pcid_allc_mp.dom().contains(pcid_allc_ptr),
        old(krnl).pcid_allc_mp.spec_index(pcid_allc_ptr).view() == old(steps).snapshot_k().pcid_allc_mp.spec_index(pcid_allc_ptr).view(),
        old(krnl).pt_mp.dom() == old(steps).snapshot_k().pt_mp.dom().insert(target_pagetable_ptr),
        forall|p: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.spec_index(p)] old(steps).snapshot_k().pt_mp.dom().contains(p)
            ==> old(krnl).pt_mp.spec_index(p) == old(steps).snapshot_k().pt_mp.spec_index(p) && old(krnl).pt_lower.view().spec_index(p) == old(steps).snapshot_k().pt_lower.view().spec_index(p),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), target_pagetable_ptr, TypedLockMode::Write),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable_ptr).is_empty(),
        old(krnl).pt_mp.spec_index(target_pagetable_ptr).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty(),
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        iommu_table is None ==> old(krnl).it_mp == old(steps).snapshot_k().it_mp,
        iommu_table matches Some(t) ==> {
            &&& old(krnl).it_mp.dom() == old(steps).snapshot_k().it_mp.dom().insert(t)
            &&& forall|p: RwLockPageTableRoot| #![trigger old(krnl).it_mp.spec_index(p)] old(steps).snapshot_k().it_mp.dom().contains(p) ==> old(krnl).it_mp.spec_index(p) == old(steps).snapshot_k().it_mp.spec_index(p)
            &&& typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), t, TypedLockMode::Write)
            &&& old(krnl).it_mp.spec_index(t).view().is_empty()
            &&& old(krnl).it_mp.spec_index(t).view().did is None
        },
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view() == old(steps).view().push(final(steps).view().last()),
        new_process_share_pcid_publish_step_pre(final(steps).view().last().old_u, cpu_id),
        new_process_share_pcid_publish_step(final(steps).view().last().old_u, final(steps).view().last().new_u, cpu_id),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(lctx).kernel_view_locking_state() is Acquire,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        forall|c: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(c)] old(lctx).cpu_lock_map().dom().contains(c) ==> {
            &&& final(krnl).cpu_arr.spec_index(c).view().view() == old(krnl).cpu_arr.spec_index(c).view().view()
            &&& final(krnl).cpu_arr.spec_index(c).view().locking_thread() == old(krnl).cpu_arr.spec_index(c).view().locking_thread()
            &&& final(krnl).cpu_arr.spec_index(c).view().being_killed() == old(krnl).cpu_arr.spec_index(c).view().being_killed()
        },
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata(),
        held_endpoints_unchanged(old(krnl).ep_mp, final(krnl).ep_mp, old(lctx)),
        final(krnl).prc_mp.dom().contains(child_ptr),
        final(krnl).prc_mp.spec_index(child_ptr).view_lock() == old(krnl).prc_mp.spec_index(child_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(child_ptr).is_init() == old(krnl).prc_mp.spec_index(child_ptr).is_init(),
        final(krnl).prc_mp.spec_index(child_ptr).view() == old(krnl).prc_mp.spec_index(child_ptr).view(),
        final(krnl).prc_mp.spec_index(child_ptr).view_rodata() == old(krnl).prc_mp.spec_index(child_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(child_ptr).locking_thread() == old(krnl).prc_mp.spec_index(child_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(child_ptr).control() == old(krnl).prc_mp.spec_index(child_ptr).control(),
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view() == (Thread {
            syscall_progress: Ghost(Some(SyscallProgress::Share4k {
                source_range: *source_range, target_range: *source_range, shared: 0,
                directory: Mmap4kDirectory::None, origin: Share4kOrigin::NewProcess(NewProcessProgress { range: *source_range, regs, endpoint_index: ep_idx, with_iommu: iommu_table is Some, pcid, child: Some(child_ptr) }),
            })),
            ..old(krnl).thrd_mp.spec_index(current_thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        final(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        final(krnl).pt_mp.dom().contains(target_pagetable_ptr),
        final(krnl).pt_mp.spec_index(target_pagetable_ptr).is_init() == old(krnl).pt_mp.spec_index(target_pagetable_ptr).is_init(),
        final(krnl).pt_mp.spec_index(target_pagetable_ptr).view() == old(krnl).pt_mp.spec_index(target_pagetable_ptr).view(),
        final(krnl).pt_mp.spec_index(target_pagetable_ptr).view_rodata() == old(krnl).pt_mp.spec_index(target_pagetable_ptr).view_rodata(),
        final(krnl).pt_mp.spec_index(target_pagetable_ptr).locking_thread() == old(krnl).pt_mp.spec_index(target_pagetable_ptr).locking_thread(),
        final(krnl).pt_mp.spec_index(target_pagetable_ptr).being_killed() == old(krnl).pt_mp.spec_index(target_pagetable_ptr).being_killed(),
        final(krnl).pt_mp.spec_index(target_pagetable_ptr).control() == old(krnl).pt_mp.spec_index(target_pagetable_ptr).control(),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), target_pagetable_ptr) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), target_pagetable_ptr),
        iommu_table matches Some(t) ==> final(krnl).it_mp.dom().contains(t) && final(krnl).it_mp.spec_index(t) == old(krnl).it_mp.spec_index(t),
{
    let ghost sharing = Some(SyscallProgress::Share4k {
        source_range: *source_range, target_range: *source_range, shared: 0,
        directory: Mmap4kDirectory::None, origin: Share4kOrigin::NewProcess(NewProcessProgress { range: *source_range, regs, endpoint_index: ep_idx, with_iommu: iommu_table is Some, pcid, child: Some(child_ptr) }),
    });
    krnl.set_thread_syscall_progress(current_thrd_ptr, Ghost(sharing), Tracked(&*lctx), Tracked(current_thread_lock_perm));
    proof {
        let ghost published_k = *krnl;
        let ghost published_lctx = *lctx;
        assert(kernel_process_added(&steps.snapshot_k(), &*krnl, child_ptr)) by { reveal(kernel_process_added); };
        krnl.kernel_step_boundary_process_added(&mut *lctx, &mut *steps, child_ptr, current_thrd_ptr);
        assert(new_process_share_pcid_publish_step_pre(steps.view().last().old_u, cpu_id) && new_process_share_pcid_publish_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id)) by {
            reveal(kernel_thread_quota_4k_changed);
            kernel_process_published_and_parent_unlocked_implies_u_step(&old(steps).snapshot_k(), &published_k, &published_lctx, parent_ptr, child_ptr, current_thrd_ptr,
                ctn_ptr, target_pagetable_ptr, iommu_table, pcid_allc_ptr, pcid, sharing);
            new_process_share_pcid_publish_step_pre_from_k(&old(steps).snapshot_k(), cpu_id, parent_ptr, current_thrd_ptr);
            new_process_publish_step_from_u(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(published_k), cpu_id, parent_ptr, child_ptr, current_thrd_ptr,
                ctn_ptr, *source_range, regs, ep_idx, iommu_table is Some, pcid);
        };
    }
}
} // verus!
