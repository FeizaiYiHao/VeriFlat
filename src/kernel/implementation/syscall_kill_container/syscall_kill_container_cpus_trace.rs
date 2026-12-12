use vstd::prelude::*;
use vstd::assert_seqs_equal;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_process::syscall_kill_process_spec::kill_killer;

verus! {
/// The killer on `cpu_id` write-holding its cpu, its cpu's container, its process `prc_ptr`, itself `thrd_ptr`,
/// and the marked container `ctn_ptr` below its cpu's container satisfies the container kill's step precondition
/// on `krnl` with that container at `stage`, the container's children and processes project as they are, and its cpu
/// set, when unlocked, projects unlocked, and when write-held, projects write-locked by `cpu_id`.
pub(crate) proof fn kill_container_cpus_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, stage: ContainerKillStage,
)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, stage),
        krnl.ctn_mp.spec_index(ctn_ptr).being_killed(),
        krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            &&& kill_container_middle_step_pre(u, cpu_id)
            &&& kill_killer(u, cpu_id) == thrd_ptr
            &&& kill_container_target(u, cpu_id) == ctn_ptr
            &&& kill_container_stage(u, cpu_id) == stage
            &&& u.cpu_array[cpu_id as int].owning_container == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container
            &&& u.container_map[ctn_ptr].children == krnl.ctn_mp.spec_index(ctn_ptr).view().children.view()
            &&& u.container_map[ctn_ptr].owned_processes == krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes.view()
            &&& !krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).locked() ==> u.container_map[ctn_ptr].cpu_set_lock is Unlocked
            &&& typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set, TypedLockMode::Write)
                ==> u.container_map[ctn_ptr].cpu_set_lock == (LockStateU::WriteLocked { writer: cpu_id })
        }),
{
    let owner = krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container;
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_projection_at(krnl, cpu_id);
    krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), owner); krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
    krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    kernel_process_projection_at(krnl, prc_ptr); kernel_thread_projection_at(krnl, thrd_ptr);
    assert(krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    let set_ptr = krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set;
    if typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), set_ptr, TypedLockMode::Write) { krnl.cpu_set_mp.typed_lock_map_aligned_write_at(lctx.cpu_set_lock_map(), lctx.thread_id(), set_ptr); }
    kernel_container_projection_at(krnl, owner); kernel_container_projection_at(krnl, ctn_ptr); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    reveal(kill_container_middle_step_pre);
}

/// The unlocked cpu `moved`, which is not Running and is the lowest-numbered cpu `ctn_ptr` still owns, projects so.
pub(crate) proof fn kill_container_move_cpu_pre_from_k(krnl: &KernelK, moved: CpuId, ctn_ptr: RwLockContainerPtr)
    requires
        krnl.inv(),
        forall|j: CpuId| #![trigger krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(j)]
            j < moved ==> !krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(j),
        index_valid(NUM_CPUS, moved),
        krnl.cpu_arr.spec_index(moved).view().locking_thread() is None,
        !(krnl.cpu_arr.spec_index(moved).view().view().view().state is Running),
        krnl.cpu_arr.spec_index(moved).view().view().view().owning_container == ctn_ptr,
    ensures
        kernel_k_to_kernel_u(*krnl).cpu_array.len() == NUM_CPUS,
        ({
            let cpu = kernel_k_to_kernel_u(*krnl).cpu_array[moved as int];
            &&& cpu.owning_container == ctn_ptr
            &&& cpu.state is Idle || cpu.state is Off
            &&& cpu.lock_state is Unlocked
        }),
        forall|j: int| #![trigger kernel_k_to_kernel_u(*krnl).cpu_array[j]] 0 <= j < moved ==> kernel_k_to_kernel_u(*krnl).cpu_array[j].owning_container != ctn_ptr,
{ kernel_cpu_projection_at(krnl, moved); kernel_k_to_kernel_u_implies_cpu_array_from_cpu_arr(krnl); reveal(container_cpu_wf); }

/// Marking and write-locking the cpu set of the marked target `ctn_ptr`, which has no child containers and no
/// processes, and moving the kill on to its cpus is a middle step of the container kill.
pub(crate) proof fn kill_container_mark_cpu_set_step_from_u(pre: KernelU, marked: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        kill_container_target(pre, cpu_id) == ctn_ptr,
        kill_container_stage(pre, cpu_id) is Walk,
        pre.container_map[ctn_ptr].children.len() == 0,
        pre.container_map[ctn_ptr].owned_processes.is_empty(),
        pre.container_map[ctn_ptr].cpu_set_lock is Unlocked,
        marked == (KernelU {
            container_map: pre.container_map.insert(ctn_ptr, ContainerU { cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id }, cpu_set_killed: true, ..pre.container_map[ctn_ptr] }), ..pre
        }),
        post == (KernelU {
            thread_map: marked.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(ctn_ptr, ContainerKillStage::Cpus), ..marked.thread_map[thrd_ptr] }),
            ..marked
        }),
    ensures kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_container_mark_cpu_set_step); }

/// Moving the unlocked Idle or Off cpu `moved` of the marked target `ctn_ptr` to the killer's container
/// `owner_ptr` and dropping the target's offline request for it is a middle step of the container kill.
pub(crate) proof fn kill_container_move_cpu_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, moved: CpuId)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_container_target(pre, cpu_id) == ctn_ptr,
        kill_container_stage(pre, cpu_id) is Cpus,
        pre.container_map[ctn_ptr].cpu_set_lock == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.cpu_array[cpu_id as int].owning_container == owner_ptr,
        owner_ptr != ctn_ptr,
        index_valid(NUM_CPUS, moved),
        pre.cpu_array[moved as int].owning_container == ctn_ptr,
        forall|j: int| #![trigger pre.cpu_array[j]] 0 <= j < moved ==> pre.cpu_array[j].owning_container != ctn_ptr,
        pre.cpu_array[moved as int].state is Idle || pre.cpu_array[moved as int].state is Off,
        pre.cpu_array[moved as int].lock_state is Unlocked,
        ({
            let target = pre.container_map[ctn_ptr];
            &&& pre.cpu_array.len() == NUM_CPUS
            &&& target.cpu_offline_requests.len() == NUM_CPUS
            &&& post == (KernelU {
                cpu_array: pre.cpu_array.update(moved as int, CpuU { owning_container: owner_ptr, ..pre.cpu_array[moved as int] }),
                container_map: pre.container_map.insert(ctn_ptr, ContainerU { cpu_offline_requests: target.cpu_offline_requests.update(moved as int, false), ..target }),
                ..pre
            })
        }),
    ensures kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{
    let target = pre.container_map[ctn_ptr];
    let moved_set = Set::range(0usize, NUM_CPUS).filter(|i: CpuId| pre.cpu_array[i as int] != post.cpu_array[i as int]);
    assert(moved_set =~= set![moved]);
    assert_seqs_equal!(target.cpu_offline_requests.update(moved as int, false) == Seq::new(NUM_CPUS as nat, |i: int| target.cpu_offline_requests[i] && !moved_set.contains(i as CpuId)));
    reveal(kill_container_move_cpu_step);
}

/// The marked target `ctn_ptr` owning no cpu moving the kill on to its free pages is a middle step of the
/// container kill.
pub(crate) proof fn kill_container_start_pages_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr)
    requires
        kill_container_middle_step_pre(pre, cpu_id),
        kill_killer(pre, cpu_id) == thrd_ptr,
        kill_container_target(pre, cpu_id) == ctn_ptr,
        kill_container_stage(pre, cpu_id) is Cpus,
        pre.container_map[ctn_ptr].cpu_set_lock == (LockStateU::WriteLocked { writer: cpu_id }),
        forall|i: int| #![trigger pre.cpu_array[i]] 0 <= i < NUM_CPUS ==> pre.cpu_array[i].owning_container != ctn_ptr,
        post == (KernelU {
            thread_map: pre.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(ctn_ptr, ContainerKillStage::Pages), ..pre.thread_map[thrd_ptr] }),
            ..pre
        }),
    ensures kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
{ reveal(kill_container_start_pages_step); }
} // verus!
