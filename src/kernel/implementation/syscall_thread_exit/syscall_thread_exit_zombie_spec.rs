use vstd::prelude::*;
use crate::*;

verus! {
/// The running thread `thrd_ptr` of `cpu_id` becomes a zombie with its frame back in its page, and `cpu_id` goes idle on the default page
/// table: its trap-frame slot is emptied, its default-PCID needflush cell is cleared, and its default-PCID TLB entry is flushed when that
/// cell was set.
#[verifier::opaque]
pub(super) open spec fn thread_exit_running_to_zombie_eof_transition_framing(pre: KernelK, post: KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr) -> bool {
    let thread_before = pre.thrd_mp.spec_index(thrd_ptr);
    let thread_after = post.thrd_mp.spec_index(thrd_ptr);
    let cpu_before = pre.cpu_arr.spec_index(cpu_id).view();
    let cpu_after = post.cpu_arr.spec_index(cpu_id).view();
    let flush_before = pre.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID);
    let flush_after = post.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID);
    let flushed = flush_before.view().needflush;
    let empty_tlb = SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() };
    &&& post == (KernelK {
        cpu_arr: post.cpu_arr, thrd_mp: post.thrd_mp, cpu_tlb: post.cpu_tlb, pcid_needflush: post.pcid_needflush, cpu_hw_cr3_pcid: post.cpu_hw_cr3_pcid,
        cpu_trap_frame: post.cpu_trap_frame, ..pre
    })
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr)
    &&& thread_after.locking_thread() == thread_before.locking_thread()
    &&& thread_after.being_killed() == thread_before.being_killed()
    &&& thread_after.killer_info() == thread_before.killer_info()
    &&& thread_after.view_ghost() == thread_before.view_ghost()
    &&& thread_after.view() == (Thread { state: ThreadState::ZOMBIE, trap_frame: thread_after.view().trap_frame, ..thread_before.view() })
    &&& thread_after.view().trap_frame.addr() == thread_before.view().trap_frame.addr()
    &&& thread_after.view().trap_frame.view() == Some(pre.cpu_trap_frame.view().view()[cpu_id].value())
    &&& post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id)
    &&& cpu_after.is_init()
    &&& cpu_after.view().wf()
    &&& cpu_after.locking_thread() == cpu_before.locking_thread()
    &&& cpu_after.being_killed() == cpu_before.being_killed()
    &&& cpu_after.killer_info() == cpu_before.killer_info()
    &&& cpu_after.view_rodata() == cpu_before.view_rodata()
    &&& cpu_after.view_ghost() == cpu_before.view_ghost()
    &&& cpu_after.view().kernel_call_perm() == cpu_before.view().kernel_call_perm()
    &&& cpu_after.view().view() == (CpuView {
        state: CpuState::Idle, current_process: None, current_thread: None, current_pagetable: None, current_cr3: pre.dflt_pt.view().cr3, current_pcid: KERNEL_DEFAULT_PCID,
        ..cpu_before.view().view()
    })
    &&& post.cpu_tlb.view() == if flushed { pre.cpu_tlb.view().insert((cpu_id, KERNEL_DEFAULT_PCID), empty_tlb) } else { pre.cpu_tlb.view() }
    &&& post.cpu_tlb.structure_caches() == if flushed {
        pre.cpu_tlb.structure_caches().insert((cpu_id, KERNEL_DEFAULT_PCID), post.cpu_tlb.structure_cache((cpu_id, KERNEL_DEFAULT_PCID)))
    } else { pre.cpu_tlb.structure_caches() }
    &&& forall|c: CpuId, p: Pcid| #![trigger post.cpu_tlb.spec_index((c, p))] #![trigger pre.cpu_tlb.spec_index((c, p))]
        index_valid(NUM_CPUS, c) && pcid_valid(p) ==> post.cpu_tlb.spec_index((c, p)) == if flushed && c == cpu_id && p == KERNEL_DEFAULT_PCID { empty_tlb } else { pre.cpu_tlb.spec_index((c, p)) }
    &&& flush_after.view() == (PcidNeedFlush { needflush: false, ..flush_before.view() })
    &&& flush_after.is_init()
    &&& flush_after.locking_thread() == flush_before.locking_thread()
    &&& flush_after.view_ghost() == flush_before.view_ghost()
    &&& flush_after.view_rodata() == flush_before.view_rodata()
    &&& flush_after.being_killed() == flush_before.being_killed()
    &&& forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)] #![trigger pre.pcid_needflush.spec_index(c, p)]
        index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != KERNEL_DEFAULT_PCID) ==> post.pcid_needflush.spec_index(c, p) == pre.pcid_needflush.spec_index(c, p)
    &&& post.cpu_hw_cr3_pcid[cpu_id as int].view() == (pre.dflt_pt.view().cr3, KERNEL_DEFAULT_PCID)
    &&& post.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu() == pre.cpu_hw_cr3_pcid[cpu_id as int].owner_cpu()
    &&& forall|c: CpuId| #![trigger post.cpu_hw_cr3_pcid[c as int]] #![trigger pre.cpu_hw_cr3_pcid[c as int]]
        index_valid(NUM_CPUS, c) && c != cpu_id ==> post.cpu_hw_cr3_pcid[c as int] == pre.cpu_hw_cr3_pcid[c as int]
}
} // verus!
