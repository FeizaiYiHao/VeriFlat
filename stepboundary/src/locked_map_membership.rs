//! Concrete LockedMap membership calls inside a section already satisfying holdings preservation.
//! The raw writer's actor-owned permission and the carried relation are the premises.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn ctn_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockContainerPtr,
    Tracked(lctx): Tracked<&LocalContext>, perm: Tracked<LockObjPerm<Container, ReadOnlyNode<ContainerRO>, ContainerGhost, CONTAINER_HAS_KILL_STATE>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ctn_mp.dom().contains(key) == false,
        perm.view().is_init(),
        perm.view().addr() == key,
        perm.view().value().is_init(),
        perm.view().value().view().inv(),
        perm.view().value().being_killed() == false,
        perm.view().value().wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.ctn_mp.insert_with_perm(key, perm, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn prc_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockProcessPtr,
    Tracked(lctx): Tracked<&LocalContext>, perm: Tracked<LockObjPerm<Process, ReadOnlyNode<ProcessRO>, ProcessGhost, PROCESS_HAS_KILL_STATE>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.dom().contains(key) == false,
        perm.view().is_init(),
        perm.view().addr() == key,
        perm.view().value().is_init(),
        perm.view().value().view().inv(),
        perm.view().value().being_killed() == false,
        perm.view().value().wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.prc_mp.insert_with_perm(key, perm, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>, perm: Tracked<LockObjPerm<Thread, (), ThreadGhost, THREAD_HAS_KILL_STATE>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.dom().contains(key) == false,
        perm.view().is_init(),
        perm.view().addr() == key,
        perm.view().value().is_init(),
        perm.view().value().view().inv(),
        perm.view().value().being_killed() == false,
        perm.view().value().wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.thrd_mp.insert_with_perm(key, perm, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thrd_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockThreadPtr,
    Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<LockObjPerm<Thread, (), ThreadGhost, THREAD_HAS_KILL_STATE>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.dom().contains(key),
        old(krnl).thrd_mp.spec_index(key).wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.thrd_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn ep_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockEndpointPtr,
    Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<LockObjPerm<Endpoint, (), (), ENDPOINT_HAS_KILL_STATE>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ep_mp.dom().contains(key),
        old(krnl).ep_mp.spec_index(key).wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.ep_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn cpu_set_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuSetPtr,
    Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<LockObjPerm<CpuSet, (), (), CPU_SET_HAS_KILL_STATE, PerCpuReaderSlots>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_set_mp.dom().contains(key),
        old(krnl).cpu_set_mp.spec_index(key).wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.cpu_set_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pcid_allc_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPcidAllocatorPtr,
    Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<LockObjPerm<PcidAllocator, (), (), PCID_ALLOCATOR_HAS_KILL_STATE>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pcid_allc_mp.dom().contains(key),
        old(krnl).pcid_allc_mp.spec_index(key).wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.pcid_allc_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn it_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageTableRoot,
    Tracked(lctx): Tracked<&LocalContext>, perm: Tracked<LockObjPerm<IommuTable, (), (), PAGE_TABLE_HAS_KILL_STATE>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).it_mp.dom().contains(key) == false,
        perm.view().is_init(),
        perm.view().addr() == key,
        perm.view().value().is_init(),
        perm.view().value().view().inv(),
        perm.view().value().being_killed() == false,
        perm.view().value().wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.it_mp.insert_with_perm(key, perm, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn it_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageTableRoot,
    Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<LockObjPerm<IommuTable, (), (), PAGE_TABLE_HAS_KILL_STATE>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).it_mp.dom().contains(key),
        old(krnl).it_mp.spec_index(key).wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.it_mp.remove_with_perm(key, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
    ret
}


proof fn prc_mp_remove_with_perm_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, key: RwLockProcessPtr, lctx: &LocalContext,
)
    requires
        other_threads_holdings_kept(section_start, pre, lctx.thread_id()),
        pre.prc_mp.dom().contains(key),
        pre.prc_mp.spec_index(key).wlocked_by(lctx),
        post == (KernelK { prc_mp: post.prc_mp, ..pre }),
        post.prc_mp.dom() =~= pre.prc_mp.dom().remove(key),
        forall|k: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(k)]
            post.prc_mp.dom().contains(k) ==> post.prc_mp.spec_index(k) == pre.prc_mp.spec_index(k),
        forall|k: RwLockProcessPtr| #![trigger post.prc_mp.lock_id_by_key(k)]
            post.prc_mp.dom().contains(k) ==> post.prc_mp.lock_id_by_key(k) == pre.prc_mp.lock_id_by_key(k),
        ({
            let pt = section_start.prc_mp.spec_index(key).view_rodata().view().pagetable;
            forall|peer: LockThreadId| #![trigger section_start.pt_mp.spec_index(pt).locked_by_thread(peer)]
                peer != lctx.thread_id() && section_start.pt_mp.dom().contains(pt)
                ==> !section_start.pt_mp.spec_index(pt).locked_by_thread(peer)
        }),
        forall|t: RwLockThreadPtr, peer: LockThreadId|
            #![trigger holder_lock_tokens(section_start.thrd_mp.spec_index(t).locking_thread(), peer)]
            peer != lctx.thread_id() && section_start.thrd_mp.dom().contains(t)
                && holder_lock_tokens(section_start.thrd_mp.spec_index(t).locking_thread(), peer) != (None, None)
                && !thread_is_dangling(section_start.thrd_mp.spec_index(t))
                ==> section_start.thrd_mp.spec_index(t).view().owning_proc != key,
    ensures
        other_threads_holdings_kept(section_start, post, lctx.thread_id()),
{
    assert(process_objects_kept(section_start, post, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    assert(table_owners_and_windows_kept(section_start, post, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    assert(other_threads_holdings_kept(section_start, post, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

/// Carries holdings when the removed owner has no peer-held dependents.
pub fn prc_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockProcessPtr,
    Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<LockObjPerm<Process, ReadOnlyNode<ProcessRO>, ProcessGhost, PROCESS_HAS_KILL_STATE>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.spec_index(key).wlocked_by(lctx),
        ({
            let pt = section_start.prc_mp.spec_index(key).view_rodata().view().pagetable;
            forall|peer: LockThreadId| #![trigger section_start.pt_mp.spec_index(pt).locked_by_thread(peer)]
                peer != lctx.thread_id() && section_start.pt_mp.dom().contains(pt)
                ==> !section_start.pt_mp.spec_index(pt).locked_by_thread(peer)
        }),
        forall|t: RwLockThreadPtr, peer: LockThreadId|
            #![trigger holder_lock_tokens(section_start.thrd_mp.spec_index(t).locking_thread(), peer)]
            peer != lctx.thread_id() && section_start.thrd_mp.dom().contains(t)
                && holder_lock_tokens(section_start.thrd_mp.spec_index(t).locking_thread(), peer) != (None, None)
                && !thread_is_dangling(section_start.thrd_mp.spec_index(t))
                ==> section_start.thrd_mp.spec_index(t).view().owning_proc != key,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.prc_mp.remove_with_perm(key, Tracked(lctx));
    proof {
        prc_mp_remove_with_perm_eof_implies_other_threads_holdings_kept(section_start, *old(krnl), *krnl, key, lctx);
    }
    ret
}


/// Carries holdings when the removed owner has no peer-held dependents.
pub fn ctn_mp_remove_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockContainerPtr,
    Tracked(lctx): Tracked<&LocalContext>,
) -> (ret: Tracked<LockObjPerm<Container, ReadOnlyNode<ContainerRO>, ContainerGhost, CONTAINER_HAS_KILL_STATE>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ctn_mp.dom().contains(key),
        old(krnl).ctn_mp.spec_index(key).wlocked_by(lctx),
        forall|p: RwLockProcessPtr, peer: LockThreadId|
            #![trigger holder_lock_tokens(section_start.prc_mp.spec_index(p).locking_thread(), peer)]
            peer != lctx.thread_id() && section_start.prc_mp.dom().contains(p)
                && holder_lock_tokens(section_start.prc_mp.spec_index(p).locking_thread(), peer) != (None, None)
                ==> section_start.prc_mp.spec_index(p).view_rodata().view().owning_container != key,
        forall|t: RwLockThreadPtr, peer: LockThreadId|
            #![trigger holder_lock_tokens(section_start.thrd_mp.spec_index(t).locking_thread(), peer)]
            peer != lctx.thread_id() && section_start.thrd_mp.dom().contains(t)
                && holder_lock_tokens(section_start.thrd_mp.spec_index(t).locking_thread(), peer) != (None, None) ==> {
                let thread = section_start.thrd_mp.spec_index(t).view();
                &&& thread.owning_container != key
                &&& forall|i: int| #![trigger thread.upper_container_seq.view()[i]]
                    0 <= i < thread.upper_container_seq.view().len() ==> thread.upper_container_seq.view()[i] != key
            },
        forall|p: PageIndex, peer: LockThreadId|
            #![trigger holder_lock_tokens(section_start.pg_arr.spec_index(p).view().locking_thread(), peer)]
            peer != lctx.thread_id() && index_valid(NUM_PAGES, p)
                && holder_lock_tokens(section_start.pg_arr.spec_index(p).view().locking_thread(), peer) != (None, None)
                && !section_start.pg_arr.spec_index(p).view().view().is_merged()
                ==> section_start.pg_arr.spec_index(p).view().view().owning_container != key,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let ret = krnl.ctn_mp.remove_with_perm(key, Tracked(lctx));
    assert(process_objects_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    assert(cpu_and_page_slots_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}


/// A process's own write lock does not convey ownership of its separately locked page table.
pub fn prc_mp_remove_with_perm_loses_peer_table_owner(
    krnl: &mut KernelK, key: RwLockProcessPtr, Tracked(lctx): Tracked<&LocalContext>,
    Ghost(observer): Ghost<LockThreadId>,
) -> (ret: Tracked<LockObjPerm<Process, ReadOnlyNode<ProcessRO>, ProcessGhost, PROCESS_HAS_KILL_STATE>>)
    requires
        old(krnl).prc_mp.dom().contains(key),
        old(krnl).prc_mp.spec_index(key).wlocked_by(lctx),
        observer != lctx.thread_id(),
        ({
            let table = old(krnl).prc_mp.spec_index(key).view_rodata().view().pagetable;
            old(krnl).pt_mp.dom().contains(table) && old(krnl).pt_mp.spec_index(table).locked_by_thread(observer)
        }),
    ensures
        !other_threads_holdings_kept(*old(krnl), *final(krnl), lctx.thread_id()),
{
    let ret = krnl.prc_mp.remove_with_perm(key, Tracked(lctx));
    assert(!other_threads_holdings_kept(*old(krnl), *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

/// A separately held, unmerged page retains its owner requirement across raw container removal.
pub fn ctn_mp_remove_with_perm_loses_peer_page_owner(
    krnl: &mut KernelK, key: RwLockContainerPtr, Tracked(lctx): Tracked<&LocalContext>,
    Ghost(page): Ghost<PageIndex>, Ghost(observer): Ghost<LockThreadId>,
) -> (ret: Tracked<LockObjPerm<Container, ReadOnlyNode<ContainerRO>, ContainerGhost, CONTAINER_HAS_KILL_STATE>>)
    requires
        old(krnl).ctn_mp.dom().contains(key),
        old(krnl).ctn_mp.spec_index(key).wlocked_by(lctx),
        observer != lctx.thread_id(),
        index_valid(NUM_PAGES, page),
        old(krnl).pg_arr.spec_index(page).view().wlocked_by_thread(observer),
        !old(krnl).pg_arr.spec_index(page).view().view().is_merged(),
        old(krnl).pg_arr.spec_index(page).view().view().owning_container == key,
    ensures
        !other_threads_holdings_kept(*old(krnl), *final(krnl), lctx.thread_id()),
{
    let ret = krnl.ctn_mp.remove_with_perm(key, Tracked(lctx));
    assert(!other_threads_holdings_kept(*old(krnl), *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}


/// The actual publisher retypes a fresh empty table immediately before this insertion.
pub fn pt_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageTableRoot,
    Tracked(lctx): Tracked<&LocalContext>, Ghost(lower): Ghost<PageTableLower>, perm: Tracked<LockObjPerm<PageTableBigLocked, (), (), PAGE_TABLE_HAS_KILL_STATE, PerCpuReaderSlots>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pt_mp.dom().contains(key) == false,
        perm.view().is_init(),
        perm.view().addr() == key,
        perm.view().value().is_init(),
        perm.view().value().view().inv(),
        perm.view().value().being_killed() == false,
        perm.view().value().wlocked_by(lctx),
        (WholePageTable { higher: perm.view().value().view().higher, lower }).is_empty(),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.pt_mp.insert_with_perm(key, perm, Tracked(lctx));
    let ghost pre = *old(krnl);
    let ghost post = *krnl;
    assert(forall|ptr: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), ptr)]
        pre.pt_mp.dom().contains(ptr)
            ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), ptr) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), ptr)) by {
        broadcast use vstd::set::lemma_set_insert_same, vstd::set::lemma_set_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}


pub fn ep_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockEndpointPtr,
    Tracked(lctx): Tracked<&LocalContext>, perm: Tracked<LockObjPerm<Endpoint, (), (), ENDPOINT_HAS_KILL_STATE>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ep_mp.dom().contains(key) == false,
        perm.view().is_init(),
        perm.view().addr() == key,
        perm.view().value().is_init(),
        perm.view().value().view().inv(),
        perm.view().value().being_killed() == false,
        perm.view().value().wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.ep_mp.insert_with_perm(key, perm, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_set_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuSetPtr,
    Tracked(lctx): Tracked<&LocalContext>, perm: Tracked<LockObjPerm<CpuSet, (), (), CPU_SET_HAS_KILL_STATE, PerCpuReaderSlots>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_set_mp.dom().contains(key) == false,
        perm.view().is_init(),
        perm.view().addr() == key,
        perm.view().value().is_init(),
        perm.view().value().view().inv(),
        perm.view().value().being_killed() == false,
        perm.view().value().wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.cpu_set_mp.insert_with_perm(key, perm, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn pcid_allc_mp_insert_with_perm_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPcidAllocatorPtr,
    Tracked(lctx): Tracked<&LocalContext>, perm: Tracked<LockObjPerm<PcidAllocator, (), (), PCID_ALLOCATOR_HAS_KILL_STATE>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).pcid_allc_mp.dom().contains(key) == false,
        perm.view().is_init(),
        perm.view().addr() == key,
        perm.view().value().is_init(),
        perm.view().value().view().inv(),
        perm.view().value().being_killed() == false,
        perm.view().value().wlocked_by(lctx),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.pcid_allc_mp.insert_with_perm(key, perm, Tracked(lctx));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
