use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::projection_ipc::{
    kernel_ipc_accept_call_fields_implies_u_step, kernel_ipc_block_fields_implies_u_step, kernel_ipc_call_handoff_fields_implies_u_step,
    kernel_ipc_rendezvous_fields_implies_u_step, kernel_ipc_reply_handoff_fields_implies_u_step,
};

verus! {
impl KernelSteps {
    pub proof fn end_kernel_step_ipc_block(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
        edp_idx: EndpointIdx, waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_ipc_block_fields(&old(self).snapshot_k(), krnl, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid),
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)] old(self).snapshot_k().ctn_mp.dom().contains(p) ==> krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            kernel_u_ipc_block_changed(old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, thrd_ptr, edp_ptr,
                edp_idx, waiting_state, payload, flushed_default_pcid),
            final(self).snapshot_k() == *krnl,
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                let thread = old_u.thrd_mp.spec_index(thrd_ptr);
                let endpoint = old_u.edp_mp.spec_index(edp_ptr);
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Running
                &&& cpu.current_thrd == Some(thrd_ptr)
                &&& cpu.current_prc == Some(thread.owning_prc)
                &&& cpu.being_killed == old(self).snapshot_k().cpu_arr.spec_index(cpu_id).value.being_killed()
                &&& old_u.prc_mp.dom().contains(thread.owning_prc)
                &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
                &&& old_u.thrd_mp.dom().contains(thrd_ptr)
                &&& thread.lock_state is Unlocked
                &&& thread.syscall_progress is None
                &&& !thread.being_killed
                &&& thread.state == (ThreadState::RUNNING { cpu_id })
                &&& edp_idx_valid(edp_idx)
                &&& thread.edp_descriptors[edp_idx as int] == Some(edp_ptr)
                &&& old_u.edp_mp.dom().contains(edp_ptr)
                &&& endpoint.lock_state is Unlocked
                &&& !endpoint.queue.contains(thrd_ptr)
                &&& waiting_state.is_endpoint_waiting()
                &&& endpoint.queue.len() == 0 || (endpoint.queue_state is SEND) == waiting_state.is_endpoint_send_waiting()
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_ipc_block_changed);
        use_type_invariant(&*self);
        assert({
            let pre_u = kernel_k_to_kernel_u(self.snapshot_k());
            let thread = pre_u.thrd_mp.spec_index(thrd_ptr);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& pre_u.cpu_arr[cpu_id as int].being_killed == self.snapshot_k().cpu_arr.spec_index(cpu_id).value.being_killed()
            &&& thread.lock_state is Unlocked
            &&& thread.syscall_progress is None
            &&& pre_u.edp_mp.spec_index(edp_ptr).lock_state is Unlocked
            &&& pre_u.ctn_mp.dom().contains(thread.owning_ctn)
        }) by {
            reveal(kernel_ipc_block_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&self.snapshot_k()); kernel_cpu_projection_at(&self.snapshot_k(), cpu_id);
            kernel_thread_projection_at(&self.snapshot_k(), thrd_ptr); kernel_endpoint_projection_at(&self.snapshot_k(), edp_ptr);
        };
        assert(kernel_u_ipc_block_changed(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid)) by {
            kernel_ipc_block_fields_implies_u_step(&self.snapshot_k(), krnl, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid);
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_ipc_call_handoff(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
        edp_idx: EndpointIdx, callee_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_ipc_call_handoff_fields(&old(self).snapshot_k(), krnl, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid),
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)] old(self).snapshot_k().ctn_mp.dom().contains(p) ==> krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            kernel_u_ipc_call_handoff_changed(old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid),
            final(self).snapshot_k() == *krnl,
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                let caller = old_u.thrd_mp.spec_index(caller_ptr);
                let callee = old_u.thrd_mp.spec_index(callee_ptr);
                let endpoint = old_u.edp_mp.spec_index(edp_ptr);
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Running
                &&& cpu.current_thrd == Some(caller_ptr)
                &&& cpu.current_prc == Some(caller.owning_prc)
                &&& old_u.prc_mp.dom().contains(caller.owning_prc)
                &&& old_u.ctn_mp.dom().contains(caller.owning_ctn)
                &&& old_u.thrd_mp.dom().contains(caller_ptr)
                &&& caller.lock_state is Unlocked
                &&& caller.syscall_progress is None
                &&& !caller.being_killed
                &&& caller.state == (ThreadState::RUNNING { cpu_id })
                &&& caller.callee is None
                &&& edp_idx_valid(edp_idx)
                &&& caller.edp_descriptors[edp_idx as int] == Some(edp_ptr)
                &&& old_u.edp_mp.dom().contains(edp_ptr)
                &&& endpoint.lock_state is Unlocked
                &&& !endpoint.queue.contains(caller_ptr)
                &&& endpoint.queue.len() > 0
                &&& endpoint.queue[0] == callee_ptr
                &&& endpoint.queue_state is RECEIVE
                &&& callee_ptr != caller_ptr
                &&& old_u.thrd_mp.dom().contains(callee_ptr)
                &&& callee.lock_state is Unlocked
                &&& !callee.being_killed
                &&& callee.state is RECEIVING_CALL
                &&& callee.caller is None
                &&& callee.callee is None
                &&& callee.blocking_edp_ptr == Some(edp_ptr)
                &&& callee.owning_ctn == caller.owning_ctn
                &&& old_u.prc_mp.dom().contains(callee.owning_prc)
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_ipc_call_handoff_changed);
        use_type_invariant(&*self);
        assert({
            let pre_u = kernel_k_to_kernel_u(self.snapshot_k());
            let first = pre_u.thrd_mp.spec_index(caller_ptr);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& first.lock_state is Unlocked
            &&& first.syscall_progress is None
            &&& pre_u.thrd_mp.spec_index(callee_ptr).lock_state is Unlocked
            &&& pre_u.edp_mp.spec_index(edp_ptr).lock_state is Unlocked
            &&& pre_u.ctn_mp.dom().contains(first.owning_ctn)
        }) by {
            reveal(kernel_ipc_call_handoff_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&self.snapshot_k()); kernel_cpu_projection_at(&self.snapshot_k(), cpu_id);
            kernel_thread_projection_at(&self.snapshot_k(), caller_ptr); kernel_thread_projection_at(&self.snapshot_k(), callee_ptr); kernel_endpoint_projection_at(&self.snapshot_k(), edp_ptr);
        };
        assert(kernel_u_ipc_call_handoff_changed(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid)) by {
            kernel_ipc_call_handoff_fields_implies_u_step(&self.snapshot_k(), krnl, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid);
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_ipc_accept_call(tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, caller_ptr: RwLockThreadPtr)
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_ipc_accept_call_fields(&old(self).snapshot_k(), krnl, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            kernel_u_ipc_accept_call_changed(old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr),
            final(self).snapshot_k() == *krnl,
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                let callee = old_u.thrd_mp.spec_index(callee_ptr);
                let caller = old_u.thrd_mp.spec_index(caller_ptr);
                let endpoint = old_u.edp_mp.spec_index(edp_ptr);
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Running
                &&& cpu.current_thrd == Some(callee_ptr)
                &&& cpu.current_prc == Some(callee.owning_prc)
                &&& old_u.prc_mp.dom().contains(callee.owning_prc)
                &&& old_u.ctn_mp.dom().contains(callee.owning_ctn)
                &&& old_u.thrd_mp.dom().contains(callee_ptr)
                &&& callee.lock_state is Unlocked
                &&& callee.syscall_progress is None
                &&& !callee.being_killed
                &&& callee.state == (ThreadState::RUNNING { cpu_id })
                &&& callee.caller is None
                &&& callee.callee is None
                &&& edp_idx_valid(edp_idx)
                &&& callee.edp_descriptors[edp_idx as int] == Some(edp_ptr)
                &&& old_u.edp_mp.dom().contains(edp_ptr)
                &&& endpoint.lock_state is Unlocked
                &&& !endpoint.queue.contains(callee_ptr)
                &&& endpoint.queue.len() > 0
                &&& endpoint.queue[0] == caller_ptr
                &&& endpoint.queue_state is SEND
                &&& caller_ptr != callee_ptr
                &&& old_u.thrd_mp.dom().contains(caller_ptr)
                &&& caller.lock_state is Unlocked
                &&& !caller.being_killed
                &&& caller.state is CALLING
                &&& caller.callee is None
                &&& caller.blocking_edp_ptr == Some(edp_ptr)
                &&& caller.owning_ctn == callee.owning_ctn
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_ipc_accept_call_changed);
        use_type_invariant(&*self);
        assert({
            let pre_u = kernel_k_to_kernel_u(self.snapshot_k());
            let first = pre_u.thrd_mp.spec_index(callee_ptr);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& first.lock_state is Unlocked
            &&& first.syscall_progress is None
            &&& pre_u.thrd_mp.spec_index(caller_ptr).lock_state is Unlocked
            &&& pre_u.edp_mp.spec_index(edp_ptr).lock_state is Unlocked
            &&& pre_u.ctn_mp.dom().contains(first.owning_ctn)
        }) by {
            reveal(kernel_ipc_accept_call_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&self.snapshot_k()); kernel_cpu_projection_at(&self.snapshot_k(), cpu_id);
            kernel_thread_projection_at(&self.snapshot_k(), callee_ptr); kernel_thread_projection_at(&self.snapshot_k(), caller_ptr); kernel_endpoint_projection_at(&self.snapshot_k(), edp_ptr);
        };
        assert(kernel_u_ipc_accept_call_changed(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr)) by {
            kernel_ipc_accept_call_fields_implies_u_step(&self.snapshot_k(), krnl, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr);
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_ipc_reply_handoff(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
        edp_idx: EndpointIdx, caller_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_ipc_reply_handoff_fields(&old(self).snapshot_k(), krnl, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid),
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)] old(self).snapshot_k().ctn_mp.dom().contains(p) ==> krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            kernel_u_ipc_reply_handoff_changed(old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid),
            final(self).snapshot_k() == *krnl,
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                let callee = old_u.thrd_mp.spec_index(callee_ptr);
                let caller = old_u.thrd_mp.spec_index(caller_ptr);
                let endpoint = old_u.edp_mp.spec_index(edp_ptr);
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Running
                &&& cpu.current_thrd == Some(callee_ptr)
                &&& cpu.current_prc == Some(callee.owning_prc)
                &&& old_u.prc_mp.dom().contains(callee.owning_prc)
                &&& old_u.ctn_mp.dom().contains(callee.owning_ctn)
                &&& old_u.thrd_mp.dom().contains(callee_ptr)
                &&& callee.lock_state is Unlocked
                &&& callee.syscall_progress is None
                &&& !callee.being_killed
                &&& callee.state == (ThreadState::RUNNING { cpu_id })
                &&& callee.caller == Some(caller_ptr)
                &&& callee.callee is None
                &&& edp_idx_valid(edp_idx)
                &&& callee.edp_descriptors[edp_idx as int] == Some(edp_ptr)
                &&& old_u.edp_mp.dom().contains(edp_ptr)
                &&& endpoint.lock_state is Unlocked
                &&& !endpoint.queue.contains(callee_ptr)
                &&& endpoint.queue.len() == 0 || endpoint.queue_state is RECEIVE
                &&& caller_ptr != callee_ptr
                &&& old_u.thrd_mp.dom().contains(caller_ptr)
                &&& caller.lock_state is Unlocked
                &&& !caller.being_killed
                &&& caller.state is WAITING_REPLY
                &&& caller.callee == Some(callee_ptr)
                &&& caller.owning_ctn == callee.owning_ctn
                &&& old_u.prc_mp.dom().contains(caller.owning_prc)
            },
    {
        hide(kernel_k_to_kernel_u_unfolded);
        reveal(kernel_u_ipc_reply_handoff_changed);
        use_type_invariant(&*self);
        assert({
            let pre_u = kernel_k_to_kernel_u(self.snapshot_k());
            let first = pre_u.thrd_mp.spec_index(callee_ptr);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& first.lock_state is Unlocked
            &&& first.syscall_progress is None
            &&& pre_u.thrd_mp.spec_index(caller_ptr).lock_state is Unlocked
            &&& pre_u.edp_mp.spec_index(edp_ptr).lock_state is Unlocked
            &&& pre_u.ctn_mp.dom().contains(first.owning_ctn)
        }) by {
            reveal(kernel_ipc_reply_handoff_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&self.snapshot_k()); kernel_cpu_projection_at(&self.snapshot_k(), cpu_id);
            kernel_thread_projection_at(&self.snapshot_k(), callee_ptr); kernel_thread_projection_at(&self.snapshot_k(), caller_ptr); kernel_endpoint_projection_at(&self.snapshot_k(), edp_ptr);
        };
        assert(kernel_u_ipc_reply_handoff_changed(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid)) by {
            kernel_ipc_reply_handoff_fields_implies_u_step(&self.snapshot_k(), krnl, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid);
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }

    pub proof fn end_kernel_step_ipc_rendezvous(
        tracked &mut self, krnl: &KernelK, tracked lctx: &LocalContext, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr,
        edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr,
        peer_result: RetValueType, cpu_transfer: Option<(CpuId, RwLockThreadPtr)>, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>, payload: IpcPayload,
        cpu_sets_locked: bool, pagetables_locked: bool,
    )
        requires
            krnl.inv(),
            lctx.lock_phase() is Release,
            lctx.pcid_allocator_lock_map().dom().is_empty(),
            lctx.pcid_counter_lock_map().dom().is_empty(),
            kernel_ipc_rendezvous_fields(&old(self).snapshot_k(), krnl, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
            krnl.cpu_op.view().view() == old(self).snapshot_k().cpu_op.view().view(),
            krnl.cpu_regs.view().view() == old(self).snapshot_k().cpu_regs.view().view(),
            krnl.cpu_fp.view().view() == old(self).snapshot_k().cpu_fp.view().view(),
            krnl.cpu_trap_frame.view().view() == old(self).snapshot_k().cpu_trap_frame.view().view(),
            krnl.cpu_set_mp.dom() == old(self).snapshot_k().cpu_set_mp.dom(),
            forall|p: RwLockCpuSetPtr| #![trigger krnl.cpu_set_mp.spec_index(p)]
                old(self).snapshot_k().cpu_set_mp.dom().contains(p) ==> krnl.cpu_set_mp.spec_index(p).locking_thread() == old(self).snapshot_k().cpu_set_mp.spec_index(p).locking_thread()
                    && krnl.cpu_set_mp.spec_index(p).being_killed() == old(self).snapshot_k().cpu_set_mp.spec_index(p).being_killed(),
            cpu_sets_locked ==> {
                let snap = old(self).snapshot_k();
                &&& snap.cpu_set_mp.spec_index(snap.ctn_mp.spec_index(snap.thrd_mp.spec_index(caller_thrd_ptr).view().owning_ctn).view_rodata().view().cpu_set).locking_thread() is None
                &&& snap.cpu_set_mp.spec_index(snap.ctn_mp.spec_index(snap.thrd_mp.spec_index(peer_thrd_ptr).view().owning_ctn).view_rodata().view().cpu_set).locking_thread() is None
            },
            pagetables_locked ==> {
                let snap = old(self).snapshot_k();
                let caller_proc = snap.thrd_mp.spec_index(caller_thrd_ptr).view().owning_prc;
                let peer_proc = snap.thrd_mp.spec_index(peer_thrd_ptr).view().owning_prc;
                &&& snap.thrd_mp.dom().contains(caller_thrd_ptr) && snap.thrd_mp.dom().contains(peer_thrd_ptr)
                &&& snap.prc_mp.dom().contains(caller_proc) && !snap.prc_mp.spec_index(caller_proc).view().zombie
                &&& snap.pt_mp.dom().contains(snap.prc_mp.spec_index(caller_proc).view().pt_ptr)
                &&& snap.pt_mp.spec_index(snap.prc_mp.spec_index(caller_proc).view().pt_ptr).locking_thread() is None
                &&& snap.prc_mp.dom().contains(peer_proc) && !snap.prc_mp.spec_index(peer_proc).view().zombie
                &&& snap.pt_mp.dom().contains(snap.prc_mp.spec_index(peer_proc).view().pt_ptr)
                &&& snap.pt_mp.spec_index(snap.prc_mp.spec_index(peer_proc).view().pt_ptr).locking_thread() is None
            },
            forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)]
                old(self).snapshot_k().ctn_mp.dom().contains(p) && krnl.ctn_mp.dom().contains(p) ==> krnl.ctn_mp.spec_index(p).locking_thread() == old(self).snapshot_k().ctn_mp.spec_index(p).locking_thread()
                    && krnl.ctn_mp.spec_index(p).write_owner_u() == old(self).snapshot_k().ctn_mp.spec_index(p).write_owner_u(),
            forall|p: RwLockProcessPtr| #![trigger krnl.prc_mp.spec_index(p)]
                old(self).snapshot_k().prc_mp.dom().contains(p) && krnl.prc_mp.dom().contains(p) ==> krnl.prc_mp.spec_index(p).locking_thread() == old(self).snapshot_k().prc_mp.spec_index(p).locking_thread(),
            forall|p: RwLockThreadPtr| #![trigger krnl.thrd_mp.spec_index(p)]
                old(self).snapshot_k().thrd_mp.dom().contains(p) && krnl.thrd_mp.dom().contains(p) ==> krnl.thrd_mp.spec_index(p).locking_thread() == old(self).snapshot_k().thrd_mp.spec_index(p).locking_thread(),
            forall|p: RwLockEndpointPtr| #![trigger krnl.edp_mp.spec_index(p)]
                old(self).snapshot_k().edp_mp.dom().contains(p) && krnl.edp_mp.dom().contains(p) ==> krnl.edp_mp.spec_index(p).locking_thread() == old(self).snapshot_k().edp_mp.spec_index(p).locking_thread(),
            forall|p: RwLockPageTableRoot| #![trigger krnl.pt_mp.spec_index(p)]
                old(self).snapshot_k().pt_mp.dom().contains(p) && krnl.pt_mp.dom().contains(p) ==> krnl.pt_mp.spec_index(p).locking_thread() == old(self).snapshot_k().pt_mp.spec_index(p).locking_thread()
                    && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(old(self).snapshot_k().pt_mp, old(self).snapshot_k().pt_lower.view(), p).lower.pt_window_locks,
            forall|p: RwLockPageTableRoot| #![trigger krnl.it_mp.spec_index(p)]
                old(self).snapshot_k().it_mp.dom().contains(p) && krnl.it_mp.dom().contains(p) ==> krnl.it_mp.spec_index(p).locking_thread() == old(self).snapshot_k().it_mp.spec_index(p).locking_thread(),
            forall|i: CpuId| #![trigger krnl.cpu_arr.spec_index(i)]
                index_valid(NUM_CPUS, i) ==> krnl.cpu_arr.spec_index(i).value.locking_thread() == old(self).snapshot_k().cpu_arr.spec_index(i).value.locking_thread(),
        ensures
            old(self).snapshot_u() == kernel_k_to_kernel_u(old(self).snapshot_k()),
            final(self).view() == old(self).view().push(KernelStep { old_u: old(self).snapshot_u(), new_u: kernel_k_to_kernel_u(*krnl) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(self).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(self).view()),
            kernel_steps_prefix_unchanged(old(self).view(), final(self).view()),
            final(self).snapshot_u() == kernel_k_to_kernel_u(*krnl),
            kernel_u_ipc_rendezvous_changed(old(self).snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, caller_thrd_ptr,
                edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
            final(self).snapshot_k() == *krnl,
            {
                let old_u = kernel_k_to_kernel_u(old(self).snapshot_k());
                let cpu = old_u.cpu_arr[cpu_id as int];
                let caller = old_u.thrd_mp.spec_index(caller_thrd_ptr);
                let peer = old_u.thrd_mp.spec_index(peer_thrd_ptr);
                let endpoint = old_u.edp_mp.spec_index(edp_ptr);
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpu.lock_state is Unlocked
                &&& cpu.state is Running
                &&& cpu.current_thrd == Some(caller_thrd_ptr)
                &&& cpu.current_prc == Some(caller.owning_prc)
                &&& old_u.prc_mp.dom().contains(caller.owning_prc)
                &&& old_u.thrd_mp.dom().contains(caller_thrd_ptr)
                &&& caller.lock_state is Unlocked
                &&& caller.syscall_progress is None
                &&& !caller.being_killed
                &&& caller.state == (ThreadState::RUNNING { cpu_id })
                &&& edp_idx_valid(edp_idx)
                &&& caller.edp_descriptors[edp_idx as int] == Some(edp_ptr)
                &&& old_u.edp_mp.dom().contains(edp_ptr)
                &&& endpoint.lock_state is Unlocked
                &&& !endpoint.queue.contains(caller_thrd_ptr)
                &&& waiting_state.is_endpoint_waiting()
                &&& endpoint.queue.len() > 0
                &&& endpoint.queue[0] == peer_thrd_ptr
                &&& (endpoint.queue_state is SEND) != waiting_state.is_endpoint_send_waiting()
                &&& old_u.thrd_mp.dom().contains(peer_thrd_ptr)
                &&& peer.lock_state is Unlocked
                &&& peer_thrd_ptr != caller_thrd_ptr
                &&& !peer.being_killed
                &&& peer.state.is_endpoint_waiting()
                &&& peer.blocking_edp_ptr == Some(edp_ptr)
                &&& old_u.ctn_mp.dom().contains(peer.owning_ctn)
                &&& old_u.ctn_mp.dom().contains(caller.owning_ctn)
                &&& cpu_sets_locked ==> old_u.ctn_mp[caller.owning_ctn].cpu_set_lock is Unlocked && old_u.ctn_mp[peer.owning_ctn].cpu_set_lock is Unlocked
                &&& cpu_transfer matches Some((transfer_cpu_id, _)) ==> old_u.cpu_arr[transfer_cpu_id as int].lock_state is Unlocked
                &&& pci_transfer matches Some((bdf, sender, _)) ==> old_u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] && old_u.prc_mp[sender].it is Some
                    ==> old_u.prc_mp[sender].it->Some_0.lock_state is Unlocked
                &&& pagetables_locked ==> old_u.prc_mp[caller.owning_prc].pt->Some_0.lock_state is Unlocked && old_u.prc_mp[peer.owning_prc].pt->Some_0.lock_state is Unlocked
            },
    {
        reveal(kernel_u_ipc_rendezvous_changed);
        use_type_invariant(&*self);
        assert({
            let pre_u = kernel_k_to_kernel_u(self.snapshot_k());
            let caller = pre_u.thrd_mp.spec_index(caller_thrd_ptr);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state is Unlocked
            &&& caller.lock_state is Unlocked
            &&& caller.syscall_progress is None
            &&& pre_u.edp_mp.spec_index(edp_ptr).lock_state is Unlocked
            &&& pre_u.thrd_mp.spec_index(peer_thrd_ptr).lock_state is Unlocked
            &&& pre_u.ctn_mp.dom().contains(caller.owning_ctn)
            &&& cpu_sets_locked ==> pre_u.ctn_mp[caller.owning_ctn].cpu_set_lock is Unlocked
                && pre_u.ctn_mp[pre_u.thrd_mp.spec_index(peer_thrd_ptr).owning_ctn].cpu_set_lock is Unlocked
            &&& cpu_transfer matches Some((transfer_cpu_id, _)) ==> pre_u.cpu_arr[transfer_cpu_id as int].lock_state is Unlocked
            &&& pci_transfer matches Some((bdf, sender, _)) ==> pre_u.iommu_root_table.attached[bdf.0 as int][bdf.1 as int][bdf.2 as int] && pre_u.prc_mp[sender].it is Some
                ==> pre_u.prc_mp[sender].it->Some_0.lock_state is Unlocked
        }) by { reveal(kernel_k_to_kernel_u); reveal(kernel_ipc_rendezvous_fields); reveal(IommuRootTable::to_u); };
        if pagetables_locked {
            let snap = self.snapshot_k();
            kernel_pagetable_mappings_projection_at(&snap, snap.thrd_mp.spec_index(caller_thrd_ptr).view().owning_prc);
            kernel_pagetable_mappings_projection_at(&snap, snap.thrd_mp.spec_index(peer_thrd_ptr).view().owning_prc);
            kernel_thread_projection_at(&snap, caller_thrd_ptr); kernel_thread_projection_at(&snap, peer_thrd_ptr);
        }
        assert(self.snapshot_k().prc_mp.dom().contains(self.snapshot_k().thrd_mp.spec_index(peer_thrd_ptr).view().owning_prc)) by {
            reveal(kernel_ipc_rendezvous_fields); reveal(kernel_process_nonlock_fields_unchanged); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, peer_thrd_ptr);
        };
        assert(kernel_u_ipc_rendezvous_changed(self.snapshot_u(), kernel_k_to_kernel_u(*krnl), cpu_id, caller_thrd_ptr,
            edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer)) by {
            kernel_ipc_rendezvous_fields_implies_u_step(&self.snapshot_k(), krnl, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer);
            reveal(kernel_k_to_kernel_u);
        };
        self.end_kernel_step_raw(krnl, lctx);
    }
}
} // verus!
