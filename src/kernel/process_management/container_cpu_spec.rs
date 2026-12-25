use vstd::prelude::*;
use crate::*;

verus! {
/// Every cpu a container owns is a valid cpu, names it as owner, carries its depth, is in the off part of its cpu set iff it is Off,
/// and runs only that container's processes and threads; every cpu's owner lists it in its cpu set.
// Proof dependencies (confirmed): container_cpu_set_wf; cpu_set_objects_wf in kill_container_cpus_eof_process_management_inv and
// reclaim_dangling_thread_eof_thread_relations.
#[verifier::opaque]
pub open spec fn container_cpu_wf(ctn_mp: ContainerLockedMap, cpu_set_mp: CpuSetLockedMap, cpu_arr: CpuLockedArray) -> bool {
    // Container -> owned cpus.
    &&& forall|c: RwLockContainerPtr, cpu_id: CpuId|
        #![trigger cpu_set_mp.spec_index(ctn_mp.spec_index(c).view_rodata().view().cpu_set).view().owned_cpus.view().contains(cpu_id)]
        #![trigger cpu_set_mp.spec_index(ctn_mp.spec_index(c).view_rodata().view().cpu_set).view().owned_cpus.off_view().contains(cpu_id)]
        #![trigger ctn_mp.spec_index(c), cpu_arr.spec_index(cpu_id)]
        ctn_mp.dom().contains(c)
            && cpu_set_mp.spec_index(ctn_mp.spec_index(c).view_rodata().view().cpu_set).view().owned_cpus.view().contains(cpu_id)
            ==> {
                let cpu = cpu_arr.spec_index(cpu_id).view().view().view();
                let owned_cpus = cpu_set_mp.spec_index(ctn_mp.spec_index(c).view_rodata().view().cpu_set).view().owned_cpus;
                // an owned cpu is a valid cpu (the cpu set's own invariant states it too)
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.owning_ctn == c
                // an owned cpu is in the off part of the set iff it is Off
                &&& owned_cpus.off_view().contains(cpu_id) == (cpu.state is Off)
                &&& cpu.current_prc is Some ==> ctn_mp.spec_index(c).view_ghost().owned_prcs.contains(cpu.current_prc->Some_0)
                &&& cpu.current_thrd is Some ==> ctn_mp.spec_index(c).view_ghost().owned_thrds.contains(cpu.current_thrd->Some_0)
            }
    // Cpu -> owning container.
    &&& forall|cpu_id: CpuId|
        #![trigger cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn]
        index_valid(NUM_CPUS, cpu_id) ==> {
            let cpu = cpu_arr.spec_index(cpu_id).view().view().view();
            &&& ctn_mp.dom().contains(cpu.owning_ctn)
            &&& cpu_set_mp.spec_index(ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().cpu_set).view().owned_cpus.view().contains(cpu_id)
            &&& ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().depth == cpu.ctn_depth
        }
}

/// An owned cpu of container `ctn_ptr` is a valid cpu index: container_cpu_set_wf at `ctn_ptr` and cpu_set_objects_wf at its cpu set.
pub proof fn container_cpu_set_wf_owned_cpu_at(ctn_mp: ContainerLockedMap, cpu_set_mp: CpuSetLockedMap, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId)
    requires
        container_cpu_set_wf(ctn_mp, cpu_set_mp),
        cpu_set_objects_wf(cpu_set_mp),
        ctn_mp.dom().contains(ctn_ptr),
        cpu_set_mp.spec_index(ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(cpu_id),
    ensures index_valid(NUM_CPUS, cpu_id),
{ reveal(container_cpu_set_wf); reveal(cpu_set_objects_wf); }

pub proof fn container_cpu_wf_cpu_at(ctn_mp: ContainerLockedMap, cpu_set_mp: CpuSetLockedMap, cpu_arr: CpuLockedArray, cpu_id: CpuId)
    requires
        container_cpu_wf(ctn_mp, cpu_set_mp, cpu_arr),
    ensures
        index_valid(NUM_CPUS, cpu_id) ==> ({
            let cpu = cpu_arr.spec_index(cpu_id).view().view().view();
            let ctn_ptr = cpu.owning_ctn;
            let owned_cpus = cpu_set_mp.spec_index(ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus;
            &&& ctn_mp.dom().contains(ctn_ptr)
            &&& owned_cpus.view().contains(cpu_id)
            &&& ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth == cpu.ctn_depth
            &&& owned_cpus.off_view().contains(cpu_id) == (cpu.state is Off)
            &&& cpu.current_prc is Some ==> ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.contains(cpu.current_prc.unwrap())
            &&& cpu.current_thrd is Some ==> ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.contains(cpu.current_thrd.unwrap())
        }),
{ reveal(container_cpu_wf); }

pub proof fn container_cpu_wf_container_at(ctn_mp: ContainerLockedMap, cpu_set_mp: CpuSetLockedMap, cpu_arr: CpuLockedArray, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId)
    requires
        container_cpu_wf(ctn_mp, cpu_set_mp, cpu_arr),
    ensures
        ctn_mp.dom().contains(ctn_ptr) && cpu_set_mp.spec_index(ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(cpu_id) ==> ({
            let cpu = cpu_arr.spec_index(cpu_id).view().view().view();
            let owned_cpus = cpu_set_mp.spec_index(ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus;
            &&& cpu.owning_ctn == ctn_ptr
            &&& owned_cpus.off_view().contains(cpu_id) == (cpu.state is Off)
            &&& cpu.current_prc is Some ==> ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.contains(cpu.current_prc.unwrap())
            &&& cpu.current_thrd is Some ==> ctn_mp.spec_index(ctn_ptr).view_ghost().owned_thrds.contains(cpu.current_thrd.unwrap())
        }),
{ reveal(container_cpu_wf); }

/// A cpu that write-holds its own lock and its own container holds the container under a recorded owner: inside a syscall a cpu
/// takes its own container only by the dynamic acquisition that records the owner.
#[verifier::opaque]
pub open spec fn cpu_own_container_write_owner_wf(ctn_mp: ContainerLockedMap, cpu_arr: CpuLockedArray) -> bool {
    forall|cpu_id: CpuId|
        #![trigger cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn]
        index_valid(NUM_CPUS, cpu_id)
            && cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id)
            && ctn_mp.dom().contains(cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn)
            && ctn_mp.spec_index(cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn).wlocked_by_thread(cpu_id)
            ==>
            ctn_mp.spec_index(cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn).write_owner() is Some
}

/// Cpu `cpu_id`, write-holding its own lock and its own container, holds the container under a recorded owner.
pub proof fn cpu_own_container_write_owner_wf_at(ctn_mp: ContainerLockedMap, cpu_arr: CpuLockedArray, cpu_id: CpuId)
    requires cpu_own_container_write_owner_wf(ctn_mp, cpu_arr),
    ensures
        index_valid(NUM_CPUS, cpu_id) && cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id)
            && ctn_mp.dom().contains(cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn)
            && ctn_mp.spec_index(cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn).wlocked_by_thread(cpu_id)
            ==> ctn_mp.spec_index(cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn).write_owner() is Some,
{ reveal(cpu_own_container_write_owner_wf); }

/// `cpu_own_container_write_owner_wf` survives a change in which a cpu that write-holds its own lock afterwards held it before
/// with the same owning container, and each container that stays records an owner, keeps its holder and control, or is not
/// write-held.
pub proof fn cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(old_container_map: ContainerLockedMap, new_container_map: ContainerLockedMap,
    cpu_set_map: CpuSetLockedMap, old_cpu_array: CpuLockedArray, new_cpu_array: CpuLockedArray)
    requires
        cpu_own_container_write_owner_wf(old_container_map, old_cpu_array),
        container_cpu_wf(old_container_map, cpu_set_map, old_cpu_array),
        forall|cpu_id: CpuId|
            #![trigger new_cpu_array.spec_index(cpu_id)]
            index_valid(NUM_CPUS, cpu_id) && new_cpu_array.spec_index(cpu_id).view().wlocked_by_thread(cpu_id) ==> {
                &&& old_cpu_array.spec_index(cpu_id).view().wlocked_by_thread(cpu_id)
                &&& new_cpu_array.spec_index(cpu_id).view().view().view().owning_ctn == old_cpu_array.spec_index(cpu_id).view().view().view().owning_ctn
            },
        forall|c_ptr: RwLockContainerPtr|
            #![trigger new_container_map.spec_index(c_ptr)]
            new_container_map.dom().contains(c_ptr) && old_container_map.dom().contains(c_ptr) ==> {
                ||| new_container_map.spec_index(c_ptr).write_owner() is Some
                ||| new_container_map.spec_index(c_ptr).locking_thread() == old_container_map.spec_index(c_ptr).locking_thread()
                    && new_container_map.spec_index(c_ptr).control() == old_container_map.spec_index(c_ptr).control()
                ||| !new_container_map.spec_index(c_ptr).wlocked()
            },
    ensures cpu_own_container_write_owner_wf(new_container_map, new_cpu_array),
{ reveal(cpu_own_container_write_owner_wf); reveal(container_cpu_wf); }
}
