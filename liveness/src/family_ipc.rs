//! Round 11: ordinary IPC, the IPC representative of the world. A send, receive, call, or receive-call whose endpoint
//! queue is empty or waits in the same direction blocks the caller (`IpcBlock`); one whose queue head waits in the opposite
//! direction schedules that head (`IpcRendezvous`). Each is one step from an unlocked cpu with an unlocked thread and
//! endpoint, so it has no inside and is never blocked, and a call records at most one step (`ipc_ordinary_syscall_trace`).
//! A rendezvous with a PCI payload moves a PCI function between the two processes, whose page tables are unlocked; the
//! head's process may be held by a killer, so `proc_kept` allows that change (`proc_pci_moved`) for a process that has
//! threads. `family_call_reply` adds the call acceptance and the reply to a live caller; the call and reply handoffs
//! (`family_call_reply`), the endpoint transfer (`family_ipc_endpoint`), and the pages transfer (`family_ipc_pages`)
//! joined the world later.
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::pagetable_locks::*;
use crate::family_kill::*;
use crate::kill_frame::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::*;

verus! {
pub open spec fn ipc_label(l: StepLabel) -> bool { l is IpcBlock || l is IpcRendezvous }

/// One call with its arguments and result.
pub ghost struct IpcCall { pub ep_idx: EndpointIdx, pub waiting_state: ThreadState, pub payload: IpcPayload, pub flushed_default_pcid: bool, pub ret: RetValueType }

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it: the block or rendezvous step, or nothing.
pub open spec fn ipc_call_trace_ok(call: IpcCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    t.len() == 0 || ipc_ordinary_syscall_trace(t, t[0].old_u, t[0].new_u, c, call.ep_idx, call.waiting_state, call.payload, call.flushed_default_pcid, call.ret)
}

pub open spec fn ipc_call_bound(call: IpcCall) -> nat { 1 }

pub proof fn ipc_call_trace_ok_implies_len_bounded(call: IpcCall, t: Seq<KernelStep>, c: CpuId)
    requires ipc_call_trace_ok(call, t, c),
    ensures t.len() <= ipc_call_bound(call),
{ reveal(ipc_ordinary_syscall_trace); }

/// A block or rendezvous step of `d` keeps every other write-locked cpu, every lock, and every pagetable; `d` is unlocked
/// before and after. The changed threads, the caller and the queue head, are unlocked and well formed; a PCI rendezvous
/// changes only the PCI functions and IOMMU domain id of the two processes, the caller's and the head's, whose page
/// tables are unlocked.
pub proof fn ipc_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), threads_wf(u), ipc_label(l), labeled_step(l, u, u2, d),
    ensures single_step_frame(u, u2, d), kill_frame(u, u2, d),
{
    reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step);
    reveal(kernel_u_cpu_ownership_wf); reveal(ipc_endpoint_at_entry);
    match l {
        StepLabel::IpcBlock { channel_index, waiting_state, payload, flushed_default_pcid } => { reveal(ipc_block_step_pre); reveal(kernel_u_ipc_block_changed); },
        StepLabel::IpcRendezvous { channel_index, waiting_state, payload } => {
            reveal(ipc_rendezvous_step_pre); reveal(kernel_u_ipc_rendezvous_changed);
            let peer = u.edp_mp[u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].edp_descriptors[channel_index as int]->Some_0].queue[0];
            assert(thread_wf_at(u.thrd_mp[peer]));
            if payload is Pci { assert(u.prc_mp[u.thrd_mp[peer].owning_prc].owned_thrds.contains(peer)) by { reveal(kernel_u_thread_ownership_wf); }; }
            reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_ownership_wf);
            let caller = u.cpu_arr[d as int].current_thrd->Some_0;
            assert(u.thrd_mp[caller].state is RUNNING);
            assert(u.ctn_mp[u.thrd_mp[caller].owning_ctn].owned_prcs.contains(u.thrd_mp[caller].owning_prc));
            assert(u.ctn_mp[u.thrd_mp[peer].owning_ctn].owned_prcs.contains(u.thrd_mp[peer].owning_prc));
        },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some { assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x })); }
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) { assert(thread_wf_at(u.thrd_mp[t])); }
    };
}
} // verus!
