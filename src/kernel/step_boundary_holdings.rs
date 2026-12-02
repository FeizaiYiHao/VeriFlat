//! Other-thread holdings preserved by a kernel step. Shared by producers and the standalone framing proofs.
use crate::*;
use vstd::prelude::*;

verus! {
/// Writer and reader tokens for one CPU, with absence represented independently for each mode.
pub open spec fn holder_lock_tokens(state: RwLockState, t: LockThreadId) -> (Option<LockToken>, Option<LockToken>) {
    match state {
        RwLockState::Write { thread_id, lock_id } =>
            (if thread_id == t { Some(lock_id) } else { None }, None),
        RwLockState::Read { reader_map } =>
            (None, if reader_map.dom().contains(t) { Some(reader_map.spec_index(t)) } else { None }),
        RwLockState::None => (None, None),
    }
}

#[verifier::inline]
pub open spec fn cpu_operations_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& forall|c: CpuId| #![trigger pre.cpu_op.view().view()[c as int]]
        index_valid(NUM_CPUS, c) && c != actor ==> {
            let aop = pre.cpu_op.view().view()[c as int];
            let bop = post.cpu_op.view().view()[c as int];
            let af = pre.cpu_trap_frame.view().view();
            let bf = post.cpu_trap_frame.view().view();
            &&& bop == aop || bop is Idle
            &&& aop is InStep ==> {
                &&& bop == aop
                &&& post.cpu_hw_cr3_pcid[c as int].view() == pre.cpu_hw_cr3_pcid[c as int].view()
                &&& bf.dom().contains(c) == af.dom().contains(c)
                &&& af.dom().contains(c) ==> bf[c] == af[c]
            }
        }
}

#[verifier::inline]
pub open spec fn process_objects_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& forall|k: RwLockContainerPtr, t: LockThreadId|
        #![trigger pre.ctn_mp.spec_index(k).locking_thread(), holder_lock_tokens(pre.ctn_mp.spec_index(k).locking_thread(), t)]
        #![trigger pre.ctn_mp.spec_index(k).locked_by_thread(t)]
        #![trigger pre.ctn_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger pre.ctn_mp.spec_index(k).wlocked_by_thread(t)]
        #![trigger post.ctn_mp.spec_index(k).locking_thread(), holder_lock_tokens(post.ctn_mp.spec_index(k).locking_thread(), t)]
        #![trigger post.ctn_mp.spec_index(k).locked_by_thread(t)]
        #![trigger post.ctn_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger post.ctn_mp.spec_index(k).wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.ctn_mp.spec_index(k);
            let b = post.ctn_mp.spec_index(k);
            let at = if pre.ctn_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.ctn_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& (pre.ctn_mp.dom().contains(k) && a.rlocked_by_thread(t)) == (post.ctn_mp.dom().contains(k) && b.rlocked_by_thread(t))
            &&& (pre.ctn_mp.dom().contains(k) && a.locked_by_thread(t)) == (post.ctn_mp.dom().contains(k) && b.locked_by_thread(t))
            &&& at != (None, None) ==> {
                &&& post.ctn_mp.lock_id_by_key(k) == pre.ctn_mp.lock_id_by_key(k)
                &&& b.view_lock() == a.view_lock()
                &&& b.is_init() == a.is_init()
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
            }
        }
    &&& forall|k: RwLockProcessPtr, t: LockThreadId|
        #![trigger pre.prc_mp.spec_index(k).locking_thread(), holder_lock_tokens(pre.prc_mp.spec_index(k).locking_thread(), t)]
        #![trigger pre.prc_mp.spec_index(k).locked_by_thread(t)]
        #![trigger pre.prc_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger pre.prc_mp.spec_index(k).wlocked_by_thread(t)]
        #![trigger post.prc_mp.spec_index(k).locking_thread(), holder_lock_tokens(post.prc_mp.spec_index(k).locking_thread(), t)]
        #![trigger post.prc_mp.spec_index(k).locked_by_thread(t)]
        #![trigger post.prc_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger post.prc_mp.spec_index(k).wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.prc_mp.spec_index(k);
            let b = post.prc_mp.spec_index(k);
            let at = if pre.prc_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.prc_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& (pre.prc_mp.dom().contains(k) && a.rlocked_by_thread(t)) == (post.prc_mp.dom().contains(k) && b.rlocked_by_thread(t))
            &&& (pre.prc_mp.dom().contains(k) && a.locked_by_thread(t)) == (post.prc_mp.dom().contains(k) && b.locked_by_thread(t))
            &&& at != (None, None) ==> {
                &&& post.prc_mp.lock_id_by_key(k) == pre.prc_mp.lock_id_by_key(k)
                &&& b.view_lock() == a.view_lock()
                &&& b.is_init() == a.is_init()
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& {
                    let owner = a.view_rodata().view().owning_container;
                    &&& post.ctn_mp.dom().contains(owner)
                    &&& post.ctn_mp.spec_index(owner).view_rodata() == pre.ctn_mp.spec_index(owner).view_rodata()
                }
            }
        }
    &&& forall|k: RwLockThreadPtr, t: LockThreadId|
        #![trigger pre.thrd_mp.spec_index(k).locking_thread(), holder_lock_tokens(pre.thrd_mp.spec_index(k).locking_thread(), t)]
        #![trigger pre.thrd_mp.spec_index(k).locked_by_thread(t)]
        #![trigger pre.thrd_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger pre.thrd_mp.spec_index(k).wlocked_by_thread(t)]
        #![trigger post.thrd_mp.spec_index(k).locking_thread(), holder_lock_tokens(post.thrd_mp.spec_index(k).locking_thread(), t)]
        #![trigger post.thrd_mp.spec_index(k).locked_by_thread(t)]
        #![trigger post.thrd_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger post.thrd_mp.spec_index(k).wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.thrd_mp.spec_index(k);
            let b = post.thrd_mp.spec_index(k);
            let at = if pre.thrd_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.thrd_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& (pre.thrd_mp.dom().contains(k) && a.rlocked_by_thread(t)) == (post.thrd_mp.dom().contains(k) && b.rlocked_by_thread(t))
            &&& (pre.thrd_mp.dom().contains(k) && a.locked_by_thread(t)) == (post.thrd_mp.dom().contains(k) && b.locked_by_thread(t))
            &&& at != (None, None) ==> {
                &&& post.thrd_mp.lock_id_by_key(k) == pre.thrd_mp.lock_id_by_key(k)
                &&& b.view_lock() == a.view_lock()
                &&& b.is_init() == a.is_init()
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& {
                    let thread = a.view();
                    let uppers = thread.upper_container_seq.view();
                    &&& post.ctn_mp.dom().contains(thread.owning_container)
                    &&& post.ctn_mp.spec_index(thread.owning_container).view_rodata() == pre.ctn_mp.spec_index(thread.owning_container).view_rodata()
                    &&& forall|i: int| #![trigger uppers[i]] 0 <= i < uppers.len() ==> post.ctn_mp.dom().contains(uppers[i]) && post.ctn_mp.spec_index(uppers[i]).view_rodata() == pre.ctn_mp.spec_index(uppers[i]).view_rodata()
                    &&& !thread_is_dangling(a) ==> post.prc_mp.dom().contains(thread.owning_proc)
                    &&& !thread_is_dangling(a) ==> post.prc_mp.spec_index(thread.owning_proc).view_rodata() == pre.prc_mp.spec_index(thread.owning_proc).view_rodata()
                }
            }
        }
    &&& forall|k: RwLockEndpointPtr, t: LockThreadId|
        #![trigger pre.ep_mp.spec_index(k).locking_thread(), holder_lock_tokens(pre.ep_mp.spec_index(k).locking_thread(), t)]
        #![trigger pre.ep_mp.spec_index(k).locked_by_thread(t)]
        #![trigger pre.ep_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger pre.ep_mp.spec_index(k).wlocked_by_thread(t)]
        #![trigger post.ep_mp.spec_index(k).locking_thread(), holder_lock_tokens(post.ep_mp.spec_index(k).locking_thread(), t)]
        #![trigger post.ep_mp.spec_index(k).locked_by_thread(t)]
        #![trigger post.ep_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger post.ep_mp.spec_index(k).wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.ep_mp.spec_index(k);
            let b = post.ep_mp.spec_index(k);
            let at = if pre.ep_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.ep_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.ep_mp.lock_id_by_key(k) == pre.ep_mp.lock_id_by_key(k)
                &&& b == a
            }
        }
    &&& forall|k: RwLockPcidAllocatorPtr, t: LockThreadId|
        #![trigger pre.pcid_allc_mp.spec_index(k).locking_thread(), holder_lock_tokens(pre.pcid_allc_mp.spec_index(k).locking_thread(), t)]
        #![trigger pre.pcid_allc_mp.spec_index(k).locked_by_thread(t)]
        #![trigger pre.pcid_allc_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger pre.pcid_allc_mp.spec_index(k).wlocked_by_thread(t)]
        #![trigger post.pcid_allc_mp.spec_index(k).locking_thread(), holder_lock_tokens(post.pcid_allc_mp.spec_index(k).locking_thread(), t)]
        #![trigger post.pcid_allc_mp.spec_index(k).locked_by_thread(t)]
        #![trigger post.pcid_allc_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger post.pcid_allc_mp.spec_index(k).wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.pcid_allc_mp.spec_index(k);
            let b = post.pcid_allc_mp.spec_index(k);
            let at = if pre.pcid_allc_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.pcid_allc_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.pcid_allc_mp.lock_id_by_key(k) == pre.pcid_allc_mp.lock_id_by_key(k)
                &&& b == a
            }
        }
}

#[verifier::inline]
pub open spec fn table_roots_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& forall|k: RwLockCpuSetPtr, t: LockThreadId|
        #![trigger pre.cpu_set_mp.spec_index(k).locking_thread(), holder_lock_tokens(pre.cpu_set_mp.spec_index(k).locking_thread(), t)]
        #![trigger pre.cpu_set_mp.spec_index(k).locked_by_thread(t)]
        #![trigger pre.cpu_set_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger pre.cpu_set_mp.spec_index(k).wlocked_by_thread(t)]
        #![trigger post.cpu_set_mp.spec_index(k).locking_thread(), holder_lock_tokens(post.cpu_set_mp.spec_index(k).locking_thread(), t)]
        #![trigger post.cpu_set_mp.spec_index(k).locked_by_thread(t)]
        #![trigger post.cpu_set_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger post.cpu_set_mp.spec_index(k).wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.cpu_set_mp.spec_index(k);
            let b = post.cpu_set_mp.spec_index(k);
            let at = if pre.cpu_set_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.cpu_set_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& (pre.cpu_set_mp.dom().contains(k) && a.rlocked_by_thread(t)) == (post.cpu_set_mp.dom().contains(k) && b.rlocked_by_thread(t))
            &&& (pre.cpu_set_mp.dom().contains(k) && a.locked_by_thread(t)) == (post.cpu_set_mp.dom().contains(k) && b.locked_by_thread(t))
            &&& at != (None, None) ==> {
                &&& post.cpu_set_mp.lock_id_by_key(k) == pre.cpu_set_mp.lock_id_by_key(k)
                &&& at.0 is Some ==> b == a
                &&& at.1 is Some ==> b.view() == a.view() && b.being_killed() == a.being_killed()
            }
        }
    &&& forall|k: RwLockPageTableRoot, t: LockThreadId|
        #![trigger pre.pt_mp.spec_index(k).locking_thread(), holder_lock_tokens(pre.pt_mp.spec_index(k).locking_thread(), t)]
        #![trigger pre.pt_mp.spec_index(k).locked_by_thread(t)]
        #![trigger pre.pt_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger pre.pt_mp.spec_index(k).wlocked_by_thread(t)]
        #![trigger post.pt_mp.spec_index(k).locking_thread(), holder_lock_tokens(post.pt_mp.spec_index(k).locking_thread(), t)]
        #![trigger post.pt_mp.spec_index(k).locked_by_thread(t)]
        #![trigger post.pt_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger post.pt_mp.spec_index(k).wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.pt_mp.spec_index(k);
            let b = post.pt_mp.spec_index(k);
            let at = if pre.pt_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.pt_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& (pre.pt_mp.dom().contains(k) && a.rlocked_by_thread(t)) == (post.pt_mp.dom().contains(k) && b.rlocked_by_thread(t))
            &&& (pre.pt_mp.dom().contains(k) && a.locked_by_thread(t)) == (post.pt_mp.dom().contains(k) && b.locked_by_thread(t))
            &&& at != (None, None) ==> {
                &&& post.pt_mp.lock_id_by_key(k) == pre.pt_mp.lock_id_by_key(k)
                &&& at.0 is Some ==> b == a
                &&& at.1 is Some ==> b.view() == a.view() && b.being_killed() == a.being_killed()
            }
        }
    &&& forall|k: RwLockPageTableRoot, t: LockThreadId|
        #![trigger pre.it_mp.spec_index(k).locking_thread(), holder_lock_tokens(pre.it_mp.spec_index(k).locking_thread(), t)]
        #![trigger pre.it_mp.spec_index(k).locked_by_thread(t)]
        #![trigger pre.it_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger pre.it_mp.spec_index(k).wlocked_by_thread(t)]
        #![trigger post.it_mp.spec_index(k).locking_thread(), holder_lock_tokens(post.it_mp.spec_index(k).locking_thread(), t)]
        #![trigger post.it_mp.spec_index(k).locked_by_thread(t)]
        #![trigger post.it_mp.spec_index(k).rlocked_by_thread(t)]
        #![trigger post.it_mp.spec_index(k).wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.it_mp.spec_index(k);
            let b = post.it_mp.spec_index(k);
            let at = if pre.it_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.it_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.it_mp.lock_id_by_key(k) == pre.it_mp.lock_id_by_key(k)
                &&& b == a
                &&& at.0 is Some && iommu_table_tlb_entries_present(pre.iommu_tlb, pre.irt.view(), pre.it_mp, k)
                    ==> iommu_table_tlb_entries_present(post.iommu_tlb, post.irt.view(), post.it_mp, k)
            }
        }
}

#[verifier::inline]
pub open spec fn cpu_and_page_slots_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& forall|k: PageIndex, t: LockThreadId|
        #![trigger pre.pg_arr.spec_index(k).view().locking_thread(), holder_lock_tokens(pre.pg_arr.spec_index(k).view().locking_thread(), t)]
        #![trigger pre.pg_arr.spec_index(k).view().locked_by_thread(t)]
        #![trigger pre.pg_arr.spec_index(k).view().rlocked_by_thread(t)]
        #![trigger pre.pg_arr.spec_index(k).view().wlocked_by_thread(t)]
        #![trigger post.pg_arr.spec_index(k).view().locking_thread(), holder_lock_tokens(post.pg_arr.spec_index(k).view().locking_thread(), t)]
        #![trigger post.pg_arr.spec_index(k).view().locked_by_thread(t)]
        #![trigger post.pg_arr.spec_index(k).view().rlocked_by_thread(t)]
        #![trigger post.pg_arr.spec_index(k).view().wlocked_by_thread(t)]
        t != actor && index_valid(NUM_PAGES, k) ==> {
            let a = pre.pg_arr.spec_index(k).view();
            let b = post.pg_arr.spec_index(k).view();
            let at = holder_lock_tokens(a.locking_thread(), t);
            let bt = holder_lock_tokens(b.locking_thread(), t);
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.pg_arr.lock_id_by_index(k) == pre.pg_arr.lock_id_by_index(k)
                &&& b == a
                &&& !a.view().is_merged() ==> {
                    let owner = a.view().owning_container;
                    &&& post.ctn_mp.dom().contains(owner)
                    &&& post.ctn_mp.spec_index(owner).view_rodata() == pre.ctn_mp.spec_index(owner).view_rodata()
                }
            }
        }
    &&& forall|k: CpuId, t: LockThreadId|
        #![trigger pre.cpu_arr.spec_index(k).view().locking_thread(), holder_lock_tokens(pre.cpu_arr.spec_index(k).view().locking_thread(), t)]
        #![trigger pre.cpu_arr.spec_index(k).view().locked_by_thread(t)]
        #![trigger pre.cpu_arr.spec_index(k).view().rlocked_by_thread(t)]
        #![trigger pre.cpu_arr.spec_index(k).view().wlocked_by_thread(t)]
        #![trigger post.cpu_arr.spec_index(k).view().locking_thread(), holder_lock_tokens(post.cpu_arr.spec_index(k).view().locking_thread(), t)]
        #![trigger post.cpu_arr.spec_index(k).view().locked_by_thread(t)]
        #![trigger post.cpu_arr.spec_index(k).view().rlocked_by_thread(t)]
        #![trigger post.cpu_arr.spec_index(k).view().wlocked_by_thread(t)]
        t != actor && index_valid(NUM_CPUS, k) ==> {
            let a = pre.cpu_arr.spec_index(k).view();
            let b = post.cpu_arr.spec_index(k).view();
            let at = holder_lock_tokens(a.locking_thread(), t);
            let bt = holder_lock_tokens(b.locking_thread(), t);
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.cpu_arr.lock_id_by_index(k) == pre.cpu_arr.lock_id_by_index(k)
                &&& b.view_lock() == a.view_lock()
                &&& b.is_init() == a.is_init()
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& b.view_ghost() == a.view_ghost()
                &&& a.view_ghost() == Some(t) ==> {
                    let op = post.cpu_op.view().view()[k as int];
                    if k != t && a.view().view().state is Running {
                        op is User || op is Trap || (op is Idle && a.being_killed())
                    } else {
                        op == pre.cpu_op.view().view()[k as int]
                    }
                }
            }
        }
    &&& forall|c: CpuId, p: Pcid, t: LockThreadId|
        #![trigger pre.pcid_needflush.spec_index(c, p).locking_thread(), holder_lock_tokens(pre.pcid_needflush.spec_index(c, p).locking_thread(), t)]
        #![trigger pre.pcid_needflush.spec_index(c, p).locked_by_thread(t)]
        #![trigger pre.pcid_needflush.spec_index(c, p).rlocked_by_thread(t)]
        #![trigger pre.pcid_needflush.spec_index(c, p).wlocked_by_thread(t)]
        #![trigger post.pcid_needflush.spec_index(c, p).locking_thread(), holder_lock_tokens(post.pcid_needflush.spec_index(c, p).locking_thread(), t)]
        #![trigger post.pcid_needflush.spec_index(c, p).locked_by_thread(t)]
        #![trigger post.pcid_needflush.spec_index(c, p).rlocked_by_thread(t)]
        #![trigger post.pcid_needflush.spec_index(c, p).wlocked_by_thread(t)]
        t != actor && index_valid(NUM_CPUS, c) && index_valid(PCID_MAX, p) ==> {
            let a = pre.pcid_needflush.spec_index(c, p);
            let b = post.pcid_needflush.spec_index(c, p);
            let at = holder_lock_tokens(a.locking_thread(), t);
            let bt = holder_lock_tokens(b.locking_thread(), t);
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.pcid_needflush.lock_id_by_index(c, p) == pre.pcid_needflush.lock_id_by_index(c, p)
                &&& b.view_lock() == a.view_lock()
                &&& b.is_init() == a.is_init()
                &&& b.view() == a.view()
                &&& b.view_rodata() == a.view_rodata()
                &&& b.locking_thread() == a.locking_thread()
                &&& b.control() == a.control()
                &&& b.view_ghost() == a.view_ghost()
            }
        }
}

#[verifier::inline]
pub open spec fn scheduler_and_offline_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& forall|k: RwLockSchedulerPtr, c: CpuId, t: LockThreadId|
        #![trigger pre.sched_mp.spec_index(k).shards.spec_index(c).view().locking_thread(), holder_lock_tokens(pre.sched_mp.spec_index(k).shards.spec_index(c).view().locking_thread(), t)]
        #![trigger pre.sched_mp.spec_index(k).shards.spec_index(c).view().locked_by_thread(t)]
        #![trigger pre.sched_mp.spec_index(k).shards.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger pre.sched_mp.spec_index(k).shards.spec_index(c).view().wlocked_by_thread(t)]
        #![trigger post.sched_mp.spec_index(k).shards.spec_index(c).view().locking_thread(), holder_lock_tokens(post.sched_mp.spec_index(k).shards.spec_index(c).view().locking_thread(), t)]
        #![trigger post.sched_mp.spec_index(k).shards.spec_index(c).view().locked_by_thread(t)]
        #![trigger post.sched_mp.spec_index(k).shards.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger post.sched_mp.spec_index(k).shards.spec_index(c).view().wlocked_by_thread(t)]
        t != actor && index_valid(NUM_CPUS, c) ==> {
            let a = pre.sched_mp.spec_index(k).shards.spec_index(c).view();
            let b = post.sched_mp.spec_index(k).shards.spec_index(c).view();
            let at = if pre.sched_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.sched_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.sched_mp.spec_index(k).shards.lock_id_by_index(c) == pre.sched_mp.spec_index(k).shards.lock_id_by_index(c)
                &&& post.sched_mp.spec_index(k).shards.spec_index(c) == pre.sched_mp.spec_index(k).shards.spec_index(c)
            }
        }
    &&& forall|k: RwLockCpuOfflineFlagsPtr, c: CpuId, t: LockThreadId|
        #![trigger pre.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().locking_thread(), holder_lock_tokens(pre.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().locking_thread(), t)]
        #![trigger pre.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().locked_by_thread(t)]
        #![trigger pre.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger pre.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().wlocked_by_thread(t)]
        #![trigger post.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().locking_thread(), holder_lock_tokens(post.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().locking_thread(), t)]
        #![trigger post.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().locked_by_thread(t)]
        #![trigger post.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger post.cpu_offline_mp.spec_index(k).flags.spec_index(c).view().wlocked_by_thread(t)]
        t != actor && index_valid(NUM_CPUS, c) ==> {
            let a = pre.cpu_offline_mp.spec_index(k).flags.spec_index(c).view();
            let b = post.cpu_offline_mp.spec_index(k).flags.spec_index(c).view();
            let at = if pre.cpu_offline_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.cpu_offline_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.cpu_offline_mp.spec_index(k).flags.lock_id_by_index(c) == pre.cpu_offline_mp.spec_index(k).flags.lock_id_by_index(c)
            }
        }
}

#[verifier::inline]
pub open spec fn allocator_4k_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& forall|k: RwLockPageAllocatorPtr, t: LockThreadId|
        #![trigger pre.allc_4k_mp.spec_index(k).quota.locking_thread(), holder_lock_tokens(pre.allc_4k_mp.spec_index(k).quota.locking_thread(), t)]
        #![trigger pre.allc_4k_mp.spec_index(k).quota.locked_by_thread(t)]
        #![trigger pre.allc_4k_mp.spec_index(k).quota.rlocked_by_thread(t)]
        #![trigger pre.allc_4k_mp.spec_index(k).quota.wlocked_by_thread(t)]
        #![trigger post.allc_4k_mp.spec_index(k).quota.locking_thread(), holder_lock_tokens(post.allc_4k_mp.spec_index(k).quota.locking_thread(), t)]
        #![trigger post.allc_4k_mp.spec_index(k).quota.locked_by_thread(t)]
        #![trigger post.allc_4k_mp.spec_index(k).quota.rlocked_by_thread(t)]
        #![trigger post.allc_4k_mp.spec_index(k).quota.wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.allc_4k_mp.spec_index(k).quota;
            let b = post.allc_4k_mp.spec_index(k).quota;
            let at = if pre.allc_4k_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.allc_4k_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& b.lock_id() == a.lock_id()
                &&& b == a
            }
        }
    &&& forall|k: RwLockPageAllocatorPtr, t: LockThreadId|
        #![trigger pre.allc_4k_mp.spec_index(k).global_pool.locking_thread(), holder_lock_tokens(pre.allc_4k_mp.spec_index(k).global_pool.locking_thread(), t)]
        #![trigger pre.allc_4k_mp.spec_index(k).global_pool.locked_by_thread(t)]
        #![trigger pre.allc_4k_mp.spec_index(k).global_pool.rlocked_by_thread(t)]
        #![trigger pre.allc_4k_mp.spec_index(k).global_pool.wlocked_by_thread(t)]
        #![trigger post.allc_4k_mp.spec_index(k).global_pool.locking_thread(), holder_lock_tokens(post.allc_4k_mp.spec_index(k).global_pool.locking_thread(), t)]
        #![trigger post.allc_4k_mp.spec_index(k).global_pool.locked_by_thread(t)]
        #![trigger post.allc_4k_mp.spec_index(k).global_pool.rlocked_by_thread(t)]
        #![trigger post.allc_4k_mp.spec_index(k).global_pool.wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.allc_4k_mp.spec_index(k).global_pool;
            let b = post.allc_4k_mp.spec_index(k).global_pool;
            let at = if pre.allc_4k_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.allc_4k_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& b.lock_id() == a.lock_id()
                &&& b == a
            }
        }
    &&& forall|k: RwLockPageAllocatorPtr, c: CpuId, t: LockThreadId|
        #![trigger pre.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), holder_lock_tokens(pre.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), t)]
        #![trigger pre.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().locked_by_thread(t)]
        #![trigger pre.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger pre.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().wlocked_by_thread(t)]
        #![trigger post.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), holder_lock_tokens(post.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), t)]
        #![trigger post.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().locked_by_thread(t)]
        #![trigger post.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger post.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view().wlocked_by_thread(t)]
        t != actor && index_valid(NUM_CPUS, c) ==> {
            let a = pre.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view();
            let b = post.allc_4k_mp.spec_index(k).cpu_caches.spec_index(c).view();
            let at = if pre.allc_4k_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.allc_4k_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.allc_4k_mp.spec_index(k).cpu_caches.lock_id_by_index(c) == pre.allc_4k_mp.spec_index(k).cpu_caches.lock_id_by_index(c)
                &&& b == a
            }
        }
}

#[verifier::inline]
pub open spec fn allocator_2m_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& forall|k: RwLockPageAllocatorPtr, t: LockThreadId|
        #![trigger pre.allc_2m_mp.spec_index(k).quota.locking_thread(), holder_lock_tokens(pre.allc_2m_mp.spec_index(k).quota.locking_thread(), t)]
        #![trigger pre.allc_2m_mp.spec_index(k).quota.locked_by_thread(t)]
        #![trigger pre.allc_2m_mp.spec_index(k).quota.rlocked_by_thread(t)]
        #![trigger pre.allc_2m_mp.spec_index(k).quota.wlocked_by_thread(t)]
        #![trigger post.allc_2m_mp.spec_index(k).quota.locking_thread(), holder_lock_tokens(post.allc_2m_mp.spec_index(k).quota.locking_thread(), t)]
        #![trigger post.allc_2m_mp.spec_index(k).quota.locked_by_thread(t)]
        #![trigger post.allc_2m_mp.spec_index(k).quota.rlocked_by_thread(t)]
        #![trigger post.allc_2m_mp.spec_index(k).quota.wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.allc_2m_mp.spec_index(k).quota;
            let b = post.allc_2m_mp.spec_index(k).quota;
            let at = if pre.allc_2m_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.allc_2m_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& b.lock_id() == a.lock_id()
                &&& b == a
            }
        }
    &&& forall|k: RwLockPageAllocatorPtr, t: LockThreadId|
        #![trigger pre.allc_2m_mp.spec_index(k).global_pool.locking_thread(), holder_lock_tokens(pre.allc_2m_mp.spec_index(k).global_pool.locking_thread(), t)]
        #![trigger pre.allc_2m_mp.spec_index(k).global_pool.locked_by_thread(t)]
        #![trigger pre.allc_2m_mp.spec_index(k).global_pool.rlocked_by_thread(t)]
        #![trigger pre.allc_2m_mp.spec_index(k).global_pool.wlocked_by_thread(t)]
        #![trigger post.allc_2m_mp.spec_index(k).global_pool.locking_thread(), holder_lock_tokens(post.allc_2m_mp.spec_index(k).global_pool.locking_thread(), t)]
        #![trigger post.allc_2m_mp.spec_index(k).global_pool.locked_by_thread(t)]
        #![trigger post.allc_2m_mp.spec_index(k).global_pool.rlocked_by_thread(t)]
        #![trigger post.allc_2m_mp.spec_index(k).global_pool.wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.allc_2m_mp.spec_index(k).global_pool;
            let b = post.allc_2m_mp.spec_index(k).global_pool;
            let at = if pre.allc_2m_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.allc_2m_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& b.lock_id() == a.lock_id()
                &&& b == a
            }
        }
    &&& forall|k: RwLockPageAllocatorPtr, c: CpuId, t: LockThreadId|
        #![trigger pre.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), holder_lock_tokens(pre.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), t)]
        #![trigger pre.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().locked_by_thread(t)]
        #![trigger pre.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger pre.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().wlocked_by_thread(t)]
        #![trigger post.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), holder_lock_tokens(post.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), t)]
        #![trigger post.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().locked_by_thread(t)]
        #![trigger post.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger post.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view().wlocked_by_thread(t)]
        t != actor && index_valid(NUM_CPUS, c) ==> {
            let a = pre.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view();
            let b = post.allc_2m_mp.spec_index(k).cpu_caches.spec_index(c).view();
            let at = if pre.allc_2m_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.allc_2m_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.allc_2m_mp.spec_index(k).cpu_caches.lock_id_by_index(c) == pre.allc_2m_mp.spec_index(k).cpu_caches.lock_id_by_index(c)
                &&& b == a
            }
        }
}

#[verifier::inline]
pub open spec fn allocator_1g_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& forall|k: RwLockPageAllocatorPtr, t: LockThreadId|
        #![trigger pre.allc_1g_mp.spec_index(k).quota.locking_thread(), holder_lock_tokens(pre.allc_1g_mp.spec_index(k).quota.locking_thread(), t)]
        #![trigger pre.allc_1g_mp.spec_index(k).quota.locked_by_thread(t)]
        #![trigger pre.allc_1g_mp.spec_index(k).quota.rlocked_by_thread(t)]
        #![trigger pre.allc_1g_mp.spec_index(k).quota.wlocked_by_thread(t)]
        #![trigger post.allc_1g_mp.spec_index(k).quota.locking_thread(), holder_lock_tokens(post.allc_1g_mp.spec_index(k).quota.locking_thread(), t)]
        #![trigger post.allc_1g_mp.spec_index(k).quota.locked_by_thread(t)]
        #![trigger post.allc_1g_mp.spec_index(k).quota.rlocked_by_thread(t)]
        #![trigger post.allc_1g_mp.spec_index(k).quota.wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.allc_1g_mp.spec_index(k).quota;
            let b = post.allc_1g_mp.spec_index(k).quota;
            let at = if pre.allc_1g_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.allc_1g_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& b.lock_id() == a.lock_id()
                &&& b == a
            }
        }
    &&& forall|k: RwLockPageAllocatorPtr, t: LockThreadId|
        #![trigger pre.allc_1g_mp.spec_index(k).global_pool.locking_thread(), holder_lock_tokens(pre.allc_1g_mp.spec_index(k).global_pool.locking_thread(), t)]
        #![trigger pre.allc_1g_mp.spec_index(k).global_pool.locked_by_thread(t)]
        #![trigger pre.allc_1g_mp.spec_index(k).global_pool.rlocked_by_thread(t)]
        #![trigger pre.allc_1g_mp.spec_index(k).global_pool.wlocked_by_thread(t)]
        #![trigger post.allc_1g_mp.spec_index(k).global_pool.locking_thread(), holder_lock_tokens(post.allc_1g_mp.spec_index(k).global_pool.locking_thread(), t)]
        #![trigger post.allc_1g_mp.spec_index(k).global_pool.locked_by_thread(t)]
        #![trigger post.allc_1g_mp.spec_index(k).global_pool.rlocked_by_thread(t)]
        #![trigger post.allc_1g_mp.spec_index(k).global_pool.wlocked_by_thread(t)]
        t != actor ==> {
            let a = pre.allc_1g_mp.spec_index(k).global_pool;
            let b = post.allc_1g_mp.spec_index(k).global_pool;
            let at = if pre.allc_1g_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.allc_1g_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& b.lock_id() == a.lock_id()
                &&& b == a
            }
        }
    &&& forall|k: RwLockPageAllocatorPtr, c: CpuId, t: LockThreadId|
        #![trigger pre.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), holder_lock_tokens(pre.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), t)]
        #![trigger pre.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().locked_by_thread(t)]
        #![trigger pre.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger pre.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().wlocked_by_thread(t)]
        #![trigger post.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), holder_lock_tokens(post.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().locking_thread(), t)]
        #![trigger post.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().locked_by_thread(t)]
        #![trigger post.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().rlocked_by_thread(t)]
        #![trigger post.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view().wlocked_by_thread(t)]
        t != actor && index_valid(NUM_CPUS, c) ==> {
            let a = pre.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view();
            let b = post.allc_1g_mp.spec_index(k).cpu_caches.spec_index(c).view();
            let at = if pre.allc_1g_mp.dom().contains(k) { holder_lock_tokens(a.locking_thread(), t) } else { (None, None) };
            let bt = if post.allc_1g_mp.dom().contains(k) { holder_lock_tokens(b.locking_thread(), t) } else { (None, None) };
            &&& bt == at
            &&& at != (None, None) ==> {
                &&& post.allc_1g_mp.spec_index(k).cpu_caches.lock_id_by_index(c) == pre.allc_1g_mp.spec_index(k).cpu_caches.lock_id_by_index(c)
                &&& b == a
            }
        }
}

#[verifier::inline]
pub open spec fn table_owners_and_windows_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& forall|p: RwLockProcessPtr, t: LockThreadId|
        #![trigger pre.prc_mp.spec_index(p).view_rodata(), pre.pt_mp.spec_index(pre.prc_mp.spec_index(p).view_rodata().view().pagetable).locked_by_thread(t)]
        #![trigger pre.prc_mp.spec_index(p).view_rodata(), holder_lock_tokens(pre.pt_mp.spec_index(pre.prc_mp.spec_index(p).view_rodata().view().pagetable).locking_thread(), t)]
        t != actor && pre.prc_mp.dom().contains(p) ==> {
            let pt = pre.prc_mp.spec_index(p).view_rodata().view().pagetable;
            pre.pt_mp.dom().contains(pt) && pre.pt_mp.spec_index(pt).locked_by_thread(t) ==> {
                &&& post.prc_mp.dom().contains(p)
                &&& post.prc_mp.spec_index(p).view_rodata() == pre.prc_mp.spec_index(p).view_rodata()
            }
        }
    &&& forall|t: LockThreadId| #![trigger holder_lock_tokens(pre.irt.locking_thread(), t)]
        t != actor ==> {
            let at = holder_lock_tokens(pre.irt.locking_thread(), t);
            &&& holder_lock_tokens(post.irt.locking_thread(), t) == at
            &&& at != (None, None) ==> post.irt == pre.irt
        }
    &&& forall|pt: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId|
        #![trigger whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).window_locked_by_thread(l4i, l3i, l2i, t)]
        #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).window_locked_by_thread(l4i, l3i, l2i, t)]
        t != actor && pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) ==> {
            let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt);
            let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), pt);
            let aw = pre.pt_mp.dom().contains(pt) && a.kernel_l4_end() <= l4i && a.window_locked_by_thread(l4i, l3i, l2i, t);
            let bw = post.pt_mp.dom().contains(pt) && b.kernel_l4_end() <= l4i && b.window_locked_by_thread(l4i, l3i, l2i, t);
            let w = WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) };
            &&& bw == aw
            &&& aw ==> {
                &&& b.window_view(w) == a.window_view(w)
                &&& forall|v: VAddr|
                    #![trigger a.mapping_4k().dom().contains(v)]
                    #![trigger b.mapping_4k().dom().contains(v)]
                    spec_v2l4index(v) == l4i && spec_v2l3index(v) == l3i && spec_v2l2index(v) == l2i ==> {
                        &&& b.mapping_4k().dom().contains(v) == a.mapping_4k().dom().contains(v)
                        &&& a.mapping_4k().dom().contains(v) ==> b.mapping_4k().spec_index(v) == a.mapping_4k().spec_index(v)
                    }
                &&& b.mapping_2m().dom().contains(w.va) == a.mapping_2m().dom().contains(w.va)
                &&& a.mapping_2m().dom().contains(w.va) ==> b.mapping_2m().spec_index(w.va) == a.mapping_2m().spec_index(w.va)
            }
        }
}

/// Non-actor physical holds and the state protected by them are preserved.
#[verifier::opaque]
pub open spec fn other_threads_holdings_kept(pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    &&& cpu_operations_kept(pre, post, actor)
    &&& process_objects_kept(pre, post, actor)
    &&& table_roots_kept(pre, post, actor)
    &&& cpu_and_page_slots_kept(pre, post, actor)
    &&& scheduler_and_offline_kept(pre, post, actor)
    &&& allocator_4k_kept(pre, post, actor)
    &&& allocator_2m_kept(pre, post, actor)
    &&& allocator_1g_kept(pre, post, actor)
    &&& table_owners_and_windows_kept(pre, post, actor)
}

pub broadcast proof fn kernel_invariant_implies_other_threads_holdings_kept_reflexive(k: KernelK, actor: LockThreadId)
    requires k.inv(),
    ensures #[trigger] other_threads_holdings_kept(k, k, actor),
{
    reveal(other_threads_holdings_kept);
    reveal(container_process_wf);
    reveal(container_thread_wf);
    reveal(process_thread_wf);
    reveal(container_owned_pages_wf);
    reveal(cpu_op_wf);
    broadcast use Seq::lemma_index_contains;
}
}
