use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
use super::syscall_ipc_page_fault_caller::lock_page_fault_caller;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_caller_pcid_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_caller_pcid_trace::caller_pcid_syscall_result_from_k;

verus! {
/// `caller_pcid()`: the PCID of the process of the running thread's recorded caller, a thread of another process of its container
/// blocked by the page-fault entry. The call write-locks the cpu, the running thread and the caller, reads the PCID from the
/// caller's process's read-only data, and releases the three locks; it changes nothing and records no step. A rejection is
/// `page_fault_caller_entry_result`.
pub fn syscall_caller_pcid(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId)
    -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).view().len() == 0,
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view().len() == 0,
        kernel_k_to_kernel_u(*final(krnl)) == kernel_k_to_kernel_u(*old(krnl)),
        !(ret is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        ret == caller_pcid_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id),
{
    let locked = match lock_page_fault_caller(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id) {
        Err(ret) => return ret,
        Ok(locked) => locked,
    };
    assert(krnl.prc_mp.view().spec_index(locked.caller_process_ptr).is_init() && krnl.prc_mp.view().spec_index(locked.caller_process_ptr).addr() == locked.caller_process_ptr) by {
        process_objects_wf_at(krnl.prc_mp, locked.caller_process_ptr);
    };
    let pcid = krnl.prc_mp.borrow_rodata(locked.caller_process_ptr).borrow().pcid;
    krnl.wunlock_thread(locked.caller_ptr, Tracked(&mut *lctx), locked.caller_lock_perm);
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, locked.thread_ptr, locked.thread_lock_perm, locked.cpu_lock_perm);
    proof {
        assert_seqs_equal!(krnl.cpu_op.view().view(), old(steps).snapshot_k().cpu_op.view().view());
        assert(kernel_k_to_kernel_u(old(steps).snapshot_k()) == kernel_k_to_kernel_u(*krnl)) by { kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&old(steps).snapshot_k(), &*krnl); };
        caller_pcid_syscall_result_from_k(&*old(krnl), cpu_id, locked.caller_ptr, locked.caller_process_ptr, pcid);
    }
    RetValueType::SuccessUsize { value: pcid }
}
} // verus!
