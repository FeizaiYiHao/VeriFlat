use vstd::prelude::*;
use crate::*;

verus! {
/// A running cpu and its RUNNING current thread name each other, the cpu's extended registers are enabled exactly when that thread uses
/// them, and a marked cpu is write-held by its current thread's killer.
#[verifier::opaque]
pub open spec fn thread_cpu_wf(thrd_mp: ThreadLockedMap, cpu_arr: CpuLockedArray) -> bool {
    // A running cpu runs a RUNNING thread of its current process.
    &&& forall|cpu_id: CpuId|
        #![trigger cpu_arr.spec_index(cpu_id).view().view().view().current_thrd]
        index_valid(NUM_CPUS, cpu_id)
            && cpu_arr.spec_index(cpu_id).view().view().view().state is Running
            ==> {
                let cpu = cpu_arr.spec_index(cpu_id).view().view().view();
                let thrd_ptr = cpu.current_thrd->Some_0;
                &&& cpu.current_thrd is Some
                &&& thrd_mp.dom().contains(thrd_ptr)
                &&& thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
                &&& cpu.current_prc is Some
                &&& thrd_mp.spec_index(thrd_ptr).view().owning_prc == cpu.current_prc->Some_0
                // The running cpu's extended registers are enabled exactly when its thread uses them.
                &&& thrd_mp.spec_index(thrd_ptr).view().uses_fp == cpu.fp_on
            }
    // A RUNNING thread is its cpu's current thread.
    &&& forall|t: RwLockThreadPtr|
        #![trigger thrd_mp.spec_index(t).view().state]
        thrd_mp.dom().contains(t)
            && thrd_mp.spec_index(t).view().state is RUNNING
            ==> {
                let cpu_id = thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu_arr.spec_index(cpu_id).view().view().view().state is Running
                &&& cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(t)
            }
    // A marked cpu is running and write-held; its current thread carries the same mark, and that thread's holder, its
    // killer, holds the cpu.
    &&& forall|cpu_id: CpuId|
        #![trigger cpu_arr.spec_index(cpu_id).view().being_killed()]
        index_valid(NUM_CPUS, cpu_id)
            && cpu_arr.spec_index(cpu_id).view().being_killed()
            ==> {
                let cpu_lock = cpu_arr.spec_index(cpu_id).view();
                let thread_lock = thrd_mp.spec_index(cpu_lock.view().view().current_thrd->Some_0);
                &&& cpu_lock.view().view().state is Running
                &&& cpu_lock.view().view().current_thrd is Some
                &&& thread_lock.killer_info() == cpu_lock.killer_info()
                &&& thread_lock.locking_thread() is Write
                &&& cpu_lock.wlocked_by_thread(thread_lock.locking_thread()->Write_thrd_id)
            }
}

pub proof fn thread_cpu_wf_cpu_at(thrd_mp: ThreadLockedMap, cpu_arr: CpuLockedArray, cpu_id: CpuId)
    requires
        thread_cpu_wf(thrd_mp, cpu_arr),
    ensures
        index_valid(NUM_CPUS, cpu_id) && cpu_arr.spec_index(cpu_id).view().view().view().state is Running ==> ({
            let cpu = cpu_arr.spec_index(cpu_id).view().view().view();
            let thrd_ptr = cpu.current_thrd.unwrap();
            &&& cpu.current_thrd is Some
            &&& thrd_mp.dom().contains(thrd_ptr)
            &&& thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
            &&& cpu.current_prc is Some
            &&& thrd_mp.spec_index(thrd_ptr).view().owning_prc == cpu.current_prc.unwrap()
            &&& thrd_mp.spec_index(thrd_ptr).view().uses_fp == cpu.fp_on
        }),
{ reveal(thread_cpu_wf); }

/// A marked cpu `cpu_id` is running and write-held by the holder of its current thread, which carries the same mark.
pub proof fn thread_cpu_wf_killed_cpu_at(thrd_mp: ThreadLockedMap, cpu_arr: CpuLockedArray, cpu_id: CpuId)
    requires
        thread_cpu_wf(thrd_mp, cpu_arr),
    ensures
        index_valid(NUM_CPUS, cpu_id) && cpu_arr.spec_index(cpu_id).view().being_killed() ==> ({
            let cpu_lock = cpu_arr.spec_index(cpu_id).view();
            let thread_lock = thrd_mp.spec_index(cpu_lock.view().view().current_thrd->Some_0);
            &&& cpu_lock.view().view().state is Running
            &&& cpu_lock.view().view().current_thrd is Some
            &&& thread_lock.killer_info() == cpu_lock.killer_info()
            &&& thread_lock.locking_thread() is Write
            &&& cpu_lock.wlocked_by_thread(thread_lock.locking_thread()->Write_thrd_id)
        }),
{ reveal(thread_cpu_wf); }

/// A running thread `thrd_ptr` is the current thread of its running cpu.
pub proof fn thread_cpu_wf_thread_at(thrd_mp: ThreadLockedMap, cpu_arr: CpuLockedArray, thrd_ptr: RwLockThreadPtr)
    requires
        thread_cpu_wf(thrd_mp, cpu_arr),
    ensures
        thrd_mp.dom().contains(thrd_ptr) && thrd_mp.spec_index(thrd_ptr).view().state is RUNNING ==> {
            let cpu_id = thrd_mp.spec_index(thrd_ptr).view().state->RUNNING_cpu_id;
            &&& index_valid(NUM_CPUS, cpu_id)
            &&& cpu_arr.spec_index(cpu_id).view().view().view().state is Running
            &&& cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr)
        },
{ reveal(thread_cpu_wf); }
}
