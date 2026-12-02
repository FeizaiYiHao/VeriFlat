use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{other_threads_holdings_kept, step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept};
use super::syscall_pci_attach_dma_eof::*;
use super::syscall_pci_spec::*;
use super::syscall_pci_trace::*;

verus! {
/// Attaches DMA translation of `(bus, device, function)`, a PCI function in the running process's page-table PCI function
/// array (read under the page-table read lock), to that process's IOMMU table: under the root-table lock and then the table's write lock, the function's context entry
/// now points at the table's root and carries the table's DID, which a table without one adopts from the function's
/// candidate DID. The trap layer validates the B/D/F.
pub fn syscall_pci_attach_dma(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, bus: usize, device: usize,
    function: usize,
) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        pci_bdf_valid(bus, device, function),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        pci_attach_dma_syscall_trace(
            final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)),
            kernel_k_to_kernel_u(*final(krnl)), cpu_id, bus, device, function, ret,
        ),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        ret == pci_attach_dma_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, bus, device, function),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        proof {
            pci_attach_dma_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, bus, device, function, RetValueType::CpuIdle);
            pci_attach_dma_result_from_k(&*old(krnl), cpu_id, bus, device, function, RetValueType::CpuIdle);
        }
        return RetValueType::CpuIdle;
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    assert({
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
        &&& cpu.current_process is Some
        &&& krnl.prc_mp.dom().contains(cpu.current_process.unwrap())
        &&& !krnl.prc_mp.spec_index(cpu.current_process.unwrap()).view().zombie
        &&& krnl.prc_mp.spec_index(cpu.current_process.unwrap()).view_rodata().view().owning_container == cpu.owning_container
    }) by { cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); };
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let prc_ptr = cpu.current_process().unwrap();
    assert({
        &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().container_depth == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().container_depth
        &&& krnl.cpu_arr.spec_index(cpu_id).view().view().view().process_depth == krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth
    }) by {
        process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
    };
    let process_res = krnl.wlock_process_unless_killed(prc_ptr, Ghost(cpu_id), Tracked(lctx));
    if process_res.is_none() {
        krnl.wunlock_own_cpu(cpu_id, Tracked(lctx), Tracked(cpu_lock_perm));
        proof {
            assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, None, Some(prc_ptr), None, None, None, None);
            pci_attach_dma_trace_stutter(
                steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, bus, device, function,
                RetValueType::ErrorProcessKilled,
            );
            pci_attach_dma_result_from_k(&*old(krnl), cpu_id, bus, device, function, RetValueType::ErrorProcessKilled);
        }
        return RetValueType::ErrorProcessKilled;
    }
    let Tracked(process_lock_perm) = process_res.unwrap();
    proof { assert(krnl.prc_mp.spec_index(prc_ptr).view().owned_threads.view().len() != 0) by {
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thread.unwrap());
    }; }
    let process = krnl.prc_mp.borrow_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(&process_lock_perm));
    let pagetable_ptr = process.pagetable;
    let iommu_table = process.iommu_table;
    proof {
        assert(old(krnl).pt_mp.dom().contains(pagetable_ptr) && krnl.pt_mp.dom().contains(pagetable_ptr)) by {
            process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); process_pagetable_wf_process_at(old(krnl).prc_mp, old(krnl).pt_mp, prc_ptr);
        };
        old(krnl).pt_mp.typed_lock_map_aligned_locked_at(old(lctx).pagetable_lock_map(), old(lctx).thread_id(), pagetable_ptr);
    }
    let Tracked(pagetable_lock_perm) = krnl.rlock_pagetable(cpu_id, pagetable_ptr, Tracked(lctx));
    proof { pagetable_perms_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_perms_wf_at(krnl.pt_mp, pagetable_ptr); }
    let owns = krnl.pt_mp.borrow_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(&pagetable_lock_perm)).higher.pci.find(bus, device, function).is_some();
    let Tracked(irt_lock_perm) = krnl.wlock_iommu_root_table(Tracked(lctx));
    let attached = krnl.irt.borrow(Tracked(&irt_lock_perm)).is_attached(bus, device, function);
    let result = if !owns { RetValueType::ErrorPciOwnerMismatch }
        else if iommu_table.is_none() { RetValueType::ErrorPciNoIommuTable }
        else if attached { RetValueType::ErrorPciAlreadyAttached }
        else { RetValueType::Success };
    proof { pci_attach_dma_result_from_k(&*old(krnl), cpu_id, bus, device, function, result); }
    proof {
        pagetable_perms_wf_implies_map_perms_wf(old(krnl).pt_mp); pagetable_perms_wf_at(old(krnl).pt_mp, pagetable_ptr);
        if old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).locking_thread() is Read {
            assert(old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_map.insert(lctx.thread_id(), pagetable_lock_perm.lock_id()).remove(lctx.thread_id())
                =~= old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_map);
        }
    }
    if !owns || iommu_table.is_none() || attached {
        krnl.wunlock_iommu_root_table(Tracked(lctx), Tracked(irt_lock_perm));
        krnl.runlock_pagetable(cpu_id, pagetable_ptr, Tracked(lctx), Tracked(pagetable_lock_perm));
        krnl.wunlock_process(prc_ptr, Tracked(lctx), Tracked(process_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.end_kernel_step_unchanged(&*krnl, &*lctx);
            pci_attach_dma_trace_stutter(
                steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, bus, device, function, result,
            );
        }
        return result;
    }
    let iommu_table_ptr = iommu_table.unwrap();
    proof {
        assert(krnl.irt.view().spec_index_owner(bus, device, function) == Some(prc_ptr)) by {
            process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
            pci_function_ownership_wf_pagetable_at(krnl.irt.view(), krnl.prc_mp, krnl.pt_mp, pagetable_ptr, (bus, device, function));
        };
        assert(krnl.it_mp.dom().contains(iommu_table_ptr) && krnl.it_mp.spec_index(iommu_table_ptr).view().proc_ptr == prc_ptr) by { process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, prc_ptr); };
    }
    let Tracked(iommu_table_lock_perm) = krnl.wlock_iommu_table(iommu_table_ptr, Tracked(lctx));
    proof {
        assert(page_ptr_valid(krnl.it_mp.spec_index(iommu_table_ptr).view().cr3)) by {
            iommu_table_perms_wf_at(krnl.it_mp, iommu_table_ptr); krnl.it_mp.spec_index(iommu_table_ptr).view().table_pages_wf_cr3_at();
        };
    }
    let ghost locked = *krnl;
    iommu_root_table_attach(
        &mut krnl.irt, &mut krnl.it_mp, iommu_table_ptr, bus, device, function, Tracked(&*lctx), Tracked(&irt_lock_perm), Tracked(&iommu_table_lock_perm),
    );
    proof { pci_attach_dma_eof(locked, *krnl, prc_ptr, iommu_table_ptr, bus, device, function, lctx.thread_id()); }
    let ghost attached_k = *krnl;
    krnl.wunlock_iommu_table(iommu_table_ptr, Tracked(lctx), Tracked(iommu_table_lock_perm));
    krnl.wunlock_iommu_root_table(Tracked(lctx), Tracked(irt_lock_perm));
    krnl.runlock_pagetable(cpu_id, pagetable_ptr, Tracked(lctx), Tracked(pagetable_lock_perm));
    krnl.wunlock_process(prc_ptr, Tracked(lctx), Tracked(process_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(lctx), Tracked(cpu_lock_perm));
    proof {
        let attach_before = steps.view();
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &locked)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&attached_k, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert({
            &&& kernel_pagetable_nonlock_fields_unchanged(steps.snapshot_k().pt_mp, steps.snapshot_k().pt_lower.view(), krnl.pt_mp, krnl.pt_lower.view())
            &&& kernel_cpu_nonlock_fields_unchanged(steps.snapshot_k().cpu_arr, krnl.cpu_arr)
            &&& kernel_process_nonlock_fields_unchanged(steps.snapshot_k().prc_mp, krnl.prc_mp)
            &&& kernel_thread_nonlock_fields_unchanged(steps.snapshot_k().thrd_mp, krnl.thrd_mp)
            &&& krnl.dflt_pt == steps.snapshot_k().dflt_pt
            &&& krnl.pci_bars == steps.snapshot_k().pci_bars
        }) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(krnl.cpu_op.view().view() =~= steps.snapshot_k().cpu_op.view().view());
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        steps.end_kernel_step_pci_attach(&*krnl, &*lctx, cpu_id, prc_ptr, bus, device, function, locked.it_mp.spec_index(iommu_table_ptr).view().cr3);
        assert({
            &&& pci_attach_dma_syscall_trace(
                steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl),
                cpu_id, bus, device, function, RetValueType::Success,
            )
        }) by {
            pci_attach_dma_step_from_u(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, prc_ptr, bus, device, function);
            pci_attach_dma_trace_step(&*steps, attach_before, kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, bus, device, function);
        };
    }
    RetValueType::Success
}
} // verus!
