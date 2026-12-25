//! Round 5: the world frames for the syscalls of rounds 1 to 4, `new_endpoint`, `alloc_quota_4k`, `mmap_4k`, and
//! `unmap_4k` (the labels of `traced_label`).
use vstd::prelude::*;
use crate::*;
use crate::trace::*;
use crate::frame::*;
use veriflat_map_4k::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;
use veriflat_syscall_new_thread::syscall_new_endpoint::syscall_new_endpoint_spec::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::syscall_alloc_quota_spec::*;

verus! {
/// A traced step keeps every other cpu, and `d` is outside every syscall or inside a traced one before and after it; the
/// container lock step and the finish step of endpoint creation leave `d` with its cpu held and nothing of its thread.
pub proof fn traced_step_implies_others_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_endpoint_locks_held(u), traced_label(l), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), cpu_outside(u, d) || in_traced(u, d) || cpu_unbound(u, d) && u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d }),
        cpu_outside(u2, d) || in_traced(u2, d),
        unmap_4k_label(l) ==> cpu_outside(u2, d) || in_unmap_4k(u2, d), op_in_step_kept(u, u2, d),
        in_new_endpoint(u2, d) ==> l is NewEndpointEnter,
{
    if held_step_label(l) { held_label_step_implies_thread_idle(u, u2, l, d); }
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by {
        traced_other_step_implies_cpu_slice_unchanged(u, u2, l, d, x);
    };
    reveal(kernel_u_cpu_ownership_wf);
    reveal(current_process_pagetable_op_locked);
    match l {
        StepLabel::ContainerLock => { reveal(container_lock_step_pre); reveal(container_lock_step); },
        StepLabel::ContainerRelease => { reveal(container_release_step_pre); reveal(container_release_step); },
        StepLabel::NewEndpointEnter { slot } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); },
        StepLabel::AllocQuota4k { alloc_amount } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { range } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { range, phase } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        StepLabel::Unmap4kEnter { range } => { reveal(unmap_4k_enter_step_pre); reveal(unmap_4k_enter_step); },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step_pre); reveal(unmap_4k_leaf_step); },
        StepLabel::Unmap4kTlbFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap4kTlbVaFlush => { reveal(unmap_4k_flush_step_pre); reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_flush_step_pre); reveal(unmap_4k_record_flush_step); },
        StepLabel::Unmap4kRefund => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_refund_step_pre); reveal(unmap_4k_exit_step); },
        _ => {},
    }
}

/// A traced step other than endpoint creation, the container lock step, the release step, and the quota step changes no
/// container, process, or endpoint lock.
pub proof fn traced_step_implies_object_locks_same(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        traced_label(l), labeled_step(l, u, u2, d), !(l is NewEndpointEnter), !(l is NewEndpointFinish), !(l is ContainerLock), !(l is ContainerRelease),
        !(l is AllocQuota4k),
    ensures object_locks_same(u, u2),
{
    match l {
        StepLabel::Mmap4kHold { range } => { reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { range, phase } => { reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step); },
        StepLabel::Unmap4kEnter { range } => { reveal(unmap_4k_enter_step); },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step); },
        StepLabel::Unmap4kTlbFlush => { reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_tlb_pcid_flushed); },
        StepLabel::Unmap4kTlbVaFlush => { reveal(current_process_tlb_va_flush_step); },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_record_flush_step); },
        StepLabel::Unmap4kRefund => {
            reveal(unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased);
            let ctn = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].owning_ctn;
            let changed = u.ctn_mp.dom().filter(|c: RwLockContainerPtr| u.ctn_mp[c] != u2.ctn_mp[c]);
            assert forall|c: RwLockContainerPtr| #![trigger u2.ctn_mp[c]] u.ctn_mp.dom().contains(c) implies u2.ctn_mp[c].lock_state == u.ctn_mp[c].lock_state
                && u2.ctn_mp[c].free_pcids == u.ctn_mp[c].free_pcids by {
                if u.ctn_mp[c] != u2.ctn_mp[c] { assert(changed.contains(c)); }
            };
        },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_exit_step); },
        _ => {},
    }
}

/// A traced step gives up no foreign hold: the container lock step and endpoint creation lock only unlocked objects, and
/// the finish, release, and quota steps unlock only those of `d`.
pub proof fn traced_step_implies_foreign_holds_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_endpoint_locks_held(u), traced_label(l), labeled_step(l, u, u2, d),
    ensures foreign_holds_kept(u, u2, d),
{
    match l {
        StepLabel::ContainerLock => { reveal(container_lock_step_pre); reveal(container_lock_step); },
        StepLabel::ContainerRelease => { reveal(container_release_step_pre); reveal(container_release_step); },
        StepLabel::NewEndpointEnter { slot } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => {
            reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed);
            assert(in_new_endpoint(u, d) && u.cpu_arr[d as int] == u.cpu_arr[d as int]);
        },
        StepLabel::AllocQuota4k { alloc_amount } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        _ => {
            traced_step_implies_object_locks_same(u, u2, l, d);
            object_locks_same_implies_foreign_holds_kept(u, u2, d);
        },
    }
}

/// A traced step keeps `new_endpoint_locks_held`: rounds 1 and 2 prove it for the pilot labels, and an `unmap_4k` step
/// keeps every other cpu, gives up no foreign hold, and leaves `d` outside endpoint creation.
pub proof fn traced_step_implies_new_endpoint_locks_held_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_endpoint_locks_held(u), traced_label(l), labeled_step(l, u, u2, d),
    ensures new_endpoint_locks_held(u2),
{
    if pilot_label(l) { pilot_step_implies_new_endpoint_locks_held(u, u2, l, d); }
    else {
        traced_step_implies_others_kept(u, u2, l, d);
        traced_step_implies_object_locks_same(u, u2, l, d);
        reveal(kernel_u_cpu_ownership_wf);
        assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] in_new_endpoint(u2, x) implies {
            let cpu = u2.cpu_arr[x as int];
            &&& cpu.lock_state == (LockStateU::WriteLocked { writer: x })
        &&& u2.ctn_mp[cpu.owning_ctn].lock_state == (LockStateU::WriteLocked { writer: x })
            &&& u2.prc_mp[cpu.current_prc->Some_0].lock_state == (LockStateU::WriteLocked { writer: x })
            &&& cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x })
            &&& edp_idx_valid(cur_thread(u2, x).syscall_progress->Some_0->NewEndpoint_edp_idx)
        } by {
            if x != d {
                assert(cpu_kept(u, u2, x));
                assert(in_new_endpoint(u, x) && u.cpu_arr[x as int] == u.cpu_arr[x as int]);
            }
        };
    }
}

/// A step that keeps every other cpu and every foreign hold, after which `d` is outside endpoint creation, keeps
/// `new_endpoint_locks_held`.
pub proof fn frame_implies_new_endpoint_locks_held_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires kernel_u_ownership_wf(u), new_endpoint_locks_held(u), others_kept(u, u2, d), foreign_holds_kept(u, u2, d), !in_new_endpoint(u2, d),
    ensures new_endpoint_locks_held(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] in_new_endpoint(u2, x) implies {
        let cpu = u2.cpu_arr[x as int];
        &&& cpu.lock_state == (LockStateU::WriteLocked { writer: x })
        &&& u2.ctn_mp[cpu.owning_ctn].lock_state == (LockStateU::WriteLocked { writer: x })
        &&& u2.prc_mp[cpu.current_prc->Some_0].lock_state == (LockStateU::WriteLocked { writer: x })
        &&& cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x })
        &&& edp_idx_valid(cur_thread(u2, x).syscall_progress->Some_0->NewEndpoint_edp_idx)
    } by {
        assert(cpu_kept(u, u2, x));
        let ux = u.cpu_arr[x as int];
        assert(in_new_endpoint(u, x) && u.cpu_arr[x as int] == ux);
        assert(u2.ctn_mp[ux.owning_ctn].lock_state == u.ctn_mp[ux.owning_ctn].lock_state);
        assert(u2.prc_mp[ux.current_prc->Some_0].lock_state == u.prc_mp[ux.current_prc->Some_0].lock_state);
    };
}
} // verus!
