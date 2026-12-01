use vstd::prelude::*;
use crate::*;

verus! {
/// The part of a step's post-state that its specification leaves open and that lies in the view of `b`: the frame and flags
/// of a new leaf entry, the pointer of a new object, the continue bit of a merge or split section, the directory level and
/// window locks a directory step installs, the quota of `b`'s containers after a refund, or the killed thread and descriptor a
/// reclaim step takes. `None` for steps whose post-view of `b` is fixed by their pre-view and label.
pub ghost enum StepChoice {
    None, Entry(MapEntry), Thread(RwLockThreadPtr), Endpoint(RwLockEndpointPtr), Process(RwLockProcessPtr, RwLockContainerPtr),
    Container(RwLockContainerPtr), Held(bool), Directory(SyscallProgress, Map<WindowVa, LockStateU>),
    Quotas(Map<RwLockContainerPtr, (usize, usize, usize)>, Option<ThreadU>), Reclaim(RwLockThreadPtr, int),
}

/// The open choice of the step `label` taken on cpu `cpu_id` from `old_u` to `new_u`, as seen by `b`.
pub open spec fn step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thrd_ptr = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let thread = old_u.thread_map[thrd_ptr];
    let progress = thread.syscall_progress->Some_0;
    let in_b = new_u.container_map.dom().filter(|c: RwLockContainerPtr| in_domain(new_u, b, c));
    let quotas = Map::new(in_b, |c: RwLockContainerPtr| (new_u.container_map[c].quota_4k, new_u.container_map[c].quota_2m, new_u.container_map[c].quota_1g));
    match label {
        StepLabel::Mmap4kLeaf => StepChoice::Entry(new_u.process_map[thread.owning_proc].pagetable->Some_0.mapping_4k[progress->Mmap4k_range.view()[progress->Mmap4k_mapped as int]]),
        StepLabel::Mmap4kDirectory => StepChoice::Directory(new_u.thread_map[thrd_ptr].syscall_progress->Some_0, new_u.process_map[thread.owning_proc].pagetable->Some_0.pagetable_window_locks),
        StepLabel::Unmap4kRefund | StepLabel::Mmap2mL1Reclaim => StepChoice::Quotas(quotas, if in_domain(new_u, b, thread.owning_container) { Some(new_u.thread_map[thrd_ptr]) } else { None }),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that the step `label` reads in `u1`, equal in `u2`: the IPC peer thread, the
/// handed-over cpu, the peer's process and container, the payload endpoint, or the source process whose mappings are copied;
/// the same premises as the `*_oc` lemmas of `ni_ipc.rs`. True for every other label.
pub open spec fn peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    let thread = u1.thread_map[u1.cpu_array[cpu_id as int].current_thread->Some_0];
    match label {
        StepLabel::IpcRendezvous { channel_index, waiting_state, payload } => {
            let peer_ptr = u1.endpoint_map[thread.endpoint_descriptors[channel_index as int]->Some_0].queue[0];
            let sent = if waiting_state is SENDING { payload } else { u1.thread_map[peer_ptr].ipc_payload };
            &&& u1.thread_map[peer_ptr] == u2.thread_map[peer_ptr]
            &&& sent matches IPCPayLoad::Cpu { cpu_id: transfer } ==> u1.cpu_array[transfer as int] == u2.cpu_array[transfer as int]
            &&& sent is Pci ==> u1.process_map[u1.thread_map[peer_ptr].owning_proc] == u2.process_map[u1.thread_map[peer_ptr].owning_proc]
        },
        _ => true,
    }
}
} // verus!
