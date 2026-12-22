use vstd::prelude::*;
use crate::*;
use super::mmap_4k_build_structure::MissingPageTableLevel;
use super::mmap_4k_build_structure_spec::*;

verus! {
/// What the directory step of one 4K directory install needs at the start `pre` of its krnl section, under the lock context `lctx`
/// of that start, for the step the install records (`directory_step`): 1 a 4K mmap of the running quota thread, 2 its 4K PCI BAR
/// map, 3 a 4K share of the running `progress_thread` into process `prc_ptr`, any other value no step fact. The install states it
/// before the section and the section's end step reads it.
#[verifier::opaque]
pub open spec fn install_one_directory_step_entry_facts(
    pre: KernelK, lctx: LocalContext, cpu_id: CpuId, level: MissingPageTableLevel, quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr,
    ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), lo: L2Index, hi: L2Index,
    write_held: bool, transfer_source: Option<RwLockContainerPtr>, progress_thread: RwLockThreadPtr, directory_step: int,
) -> bool {
    // A 4K mmap: the running quota thread records it and funds the page from its own container.
    &&& directory_step == 1
        ==>
        {
            let progress = pre.thrd_mp.spec_index(quota_thrd_ptr).view().syscall_progress.view();
            &&& transfer_source is None
            &&& progress_thread == quota_thrd_ptr
            // The quota thread runs on this cpu in process `prc_ptr` and has quota for every page still to map.
            &&& pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k > progress->Some_0->Mmap4k_range.len - progress->Some_0->Mmap4k_mapped
            &&& pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(quota_thrd_ptr)
            &&& pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr)
            &&& pre.thrd_mp.spec_index(quota_thrd_ptr).view().owning_prc == prc_ptr
            // The mmap is unfinished.
            &&& progress is Some
            &&& progress->Some_0 is Mmap4k
            &&& progress->Some_0->Mmap4k_mapped < progress->Some_0->Mmap4k_range.len
            // In the fill phase the page is an L3 page or an L4 page other than the recorded one.
            &&& progress->Some_0->Mmap4k_phase is Fill
                ==>
                level is L3 || (level is L4 && !(progress->Some_0->Mmap4k_directory is L4))
            // An L4 page of the fill phase serves a window of the range.
            &&& progress->Some_0->Mmap4k_phase is Fill
                && level is L4
                ==>
                va_range_2m_windows(progress->Some_0->Mmap4k_range).contains(WindowVa { va: spec_index2va((indices.0, indices.1, lo, 0usize)) })
            // Outside the fill phase the page lies below the recorded directory.
            &&& !(progress->Some_0->Mmap4k_phase is Fill)
                ==>
                map_4k_directory_rank(progress->Some_0->Mmap4k_directory) < map_4k_directory_rank(map_4k_installed_directory(level))
            // A new L2 page: its windows `lo..=hi` are the range's windows under L3 entry `(indices.0, indices.1)`.
            &&& level is L3
                ==>
                forall|w: WindowVa|
                    #![trigger va_range_2m_windows(progress->Some_0->Mmap4k_range).contains(w)]
                    w.wf()
                        && spec_v2l4index(w.va) == indices.0
                        && spec_v2l3index(w.va) == indices.1
                        ==>
                        va_range_2m_windows(progress->Some_0->Mmap4k_range).contains(w) == (lo <= spec_v2l2index(w.va) <= hi)
        }
    // A 4K PCI BAR map: the running quota thread records it under the table's write lock.
    &&& directory_step == 2
        ==>
        {
            let progress = pre.thrd_mp.spec_index(quota_thrd_ptr).view().syscall_progress.view();
            &&& transfer_source is None
            &&& progress_thread == quota_thrd_ptr
            &&& write_held
            // The quota thread runs on this cpu in process `prc_ptr`.
            &&& pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(quota_thrd_ptr)
            &&& pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr)
            &&& pre.thrd_mp.spec_index(quota_thrd_ptr).view().owning_prc == prc_ptr
            // The page lies below the recorded directory.
            &&& progress is Some
            &&& progress->Some_0 is MapPciBar4k
            &&& map_4k_directory_rank(progress->Some_0->MapPciBar4k_directory) < map_4k_directory_rank(map_4k_installed_directory(level))
            // A new L2 page holds exactly the window of the mapped address.
            &&& level is L3
                ==>
                {
                    &&& indices.0 == spec_v2l4index(progress->Some_0->MapPciBar4k_va)
                    &&& indices.1 == spec_v2l3index(progress->Some_0->MapPciBar4k_va)
                    &&& lo == spec_v2l2index(progress->Some_0->MapPciBar4k_va)
                    &&& hi == lo
                }
        }
    // A 4K share: the running `progress_thread` records it; `quota_thrd_ptr` funds the page for the target `prc_ptr`.
    &&& directory_step == 3
        ==>
        {
            let objects = share_4k_objects_k(pre, cpu_id);
            let progress = pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view();
            // `progress_thread` runs on this cpu and its share is unfinished.
            &&& pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(progress_thread)
            &&& progress is Some
            &&& progress->Some_0 is Share4k
            &&& progress->Some_0->Share4k_shared < progress->Some_0->Share4k_source_range.len
            // The table belongs to the target process.
            &&& pre.pt_mp.spec_index(pagetable_ptr).view().higher.prc_ptr == prc_ptr
            // A new L2 page: its windows `lo..=hi` are the target range's windows under L3 entry `(indices.0, indices.1)`.
            &&& level is L3
                ==>
                forall|w: WindowVa|
                    #![trigger va_range_2m_windows(progress->Some_0->Share4k_target_range).contains(w)]
                    w.wf()
                        && spec_v2l4index(w.va) == indices.0
                        && spec_v2l3index(w.va) == indices.1
                        ==>
                        va_range_2m_windows(progress->Some_0->Share4k_target_range).contains(w) == (lo <= spec_v2l2index(w.va) <= hi)
            // An IPC page share is still paired with its peer; a caller share still has its caller.
            &&& progress->Some_0->Share4k_origin matches Share4kOrigin::IpcPages { peer }
                ==>
                pre.thrd_mp.spec_index(peer).view().state is IPC_TRANSIT && pre.thrd_mp.spec_index(peer).view().state->IPC_TRANSIT_partner == progress_thread
            &&& progress->Some_0->Share4k_origin is ShareCaller4k
                ==>
                pre.thrd_mp.spec_index(progress_thread).view().caller is Some
            // The share's objects are the ones of this install; its source thread is write-held.
            &&& objects.target == prc_ptr
            &&& objects.quota_thrd == quota_thrd_ptr
            &&& objects.target_ctn == ctn_ptr
            &&& objects.transfer_source == transfer_source
            &&& typed_lock_map_contains_mode(lctx.thread_lock_map(), objects.source_thrd, TypedLockMode::Write)
            // The target container is present and the target process is live and owns the table.
            &&& pre.ctn_mp.dom().contains(ctn_ptr)
            &&& !pre.prc_mp.spec_index(prc_ptr).view().zombie
            &&& pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr
            // The quota thread is the share's own thread or records no progress.
            &&& progress_thread == quota_thrd_ptr || pre.thrd_mp.spec_index(quota_thrd_ptr).view().syscall_progress.view() is None
            // The table is write-held; outside IPC page and caller shares the quota thread keeps a quota beyond this page.
            &&& write_held
            &&& !(progress->Some_0->Share4k_origin is IpcPages || progress->Some_0->Share4k_origin is ShareCaller4k)
                ==>
                pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k > 1
        }
}

/// From `pre` to `post`, one directory link changes only the table `pagetable_ptr` (its object and its lower part, keeping its
/// mappings and PCI mapping counts), the page array, the quota thread `quota_thrd_ptr` (its 4K quota, its temporary 4K cache and its
/// progress, which records the installed `level`) and, with a transfer source, the owned pages of the source and of `ctn_ptr`,
/// between which the linked page `pg_ptr` moves.
#[verifier::opaque]
pub open spec fn kernel_unchanged_except_directory_link(
    pre: KernelK, post: KernelK, level: MissingPageTableLevel, quota_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot, transfer_source: Option<RwLockContainerPtr>, pg_ptr: PagePtr,
) -> bool {
    // The quota thread changes only its 4K quota, its temporary 4K cache and its progress, which records the installed level.
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, quota_thrd_ptr)
    &&& post.thrd_mp.spec_index(quota_thrd_ptr).view() == (Thread {
        quota_4k: post.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k, temp_allc_cache_4k: post.thrd_mp.spec_index(quota_thrd_ptr).view().temp_allc_cache_4k,
        syscall_progress: post.thrd_mp.spec_index(quota_thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(quota_thrd_ptr).view()
    })
    &&& post.thrd_mp.spec_index(quota_thrd_ptr).being_killed() == pre.thrd_mp.spec_index(quota_thrd_ptr).being_killed()
    &&& post.thrd_mp.spec_index(quota_thrd_ptr).view().syscall_progress.view()
        == mmap_4k_progress_after_directory(pre.thrd_mp.spec_index(quota_thrd_ptr).view().syscall_progress.view(), level)
    // Only the table's own entry changes; its 4K, 2M and 1G mappings and its PCI mapping counts stay.
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, pagetable_ptr)
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(pagetable_ptr, post.pt_lower.view().spec_index(pagetable_ptr))
    &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k()
    &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_2m()
    &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_1g()
    &&& post.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts()
    // Without a transfer source no container changes.
    &&& transfer_source is None
        ==>
        post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, ..pre })
    // With one, the linked page moves from the source's owned pages to `ctn_ptr`'s and nothing else of a container changes.
    &&& transfer_source matches Some(source)
        ==>
        {
            &&& post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
            &&& pre.ctn_mp.spec_index(source).view().owned_pgs.view().contains(pg_ptr)
            &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
            &&& forall|c: RwLockContainerPtr|
                #![trigger post.ctn_mp.spec_index(c)]
                pre.ctn_mp.dom().contains(c)
                    ==>
                    {
                        &&& post.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
                        &&& post.ctn_mp.spec_index(c).view_ghost() == pre.ctn_mp.spec_index(c).view_ghost()
                        &&& post.ctn_mp.spec_index(c).locking_thread() == pre.ctn_mp.spec_index(c).locking_thread()
                        &&& post.ctn_mp.spec_index(c).write_owner_u() == pre.ctn_mp.spec_index(c).write_owner_u()
                        &&& post.ctn_mp.spec_index(c).being_killed() == pre.ctn_mp.spec_index(c).being_killed()
                        &&& post.ctn_mp.spec_index(c).view() == (Container { owned_pgs: post.ctn_mp.spec_index(c).view().owned_pgs, ..pre.ctn_mp.spec_index(c).view() })
                        &&& post.ctn_mp.spec_index(c).view().owned_pgs.view() == if c == source { pre.ctn_mp.spec_index(c).view().owned_pgs.view().remove(pg_ptr) }
                            else if c == ctn_ptr { pre.ctn_mp.spec_index(c).view().owned_pgs.view().insert(pg_ptr) } else { pre.ctn_mp.spec_index(c).view().owned_pgs.view() }
                    }
        }
}

/// The process invariants at a live thread: its process is present, not a zombie, and neither emptied nor in the Zombie state.
pub(super) proof fn install_one_thread_process_wf_at(krnl: KernelK, thrd_ptr: RwLockThreadPtr)
    requires
        krnl.inv(),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        !thread_is_dangling(krnl.thrd_mp.spec_index(thrd_ptr)) && !krnl.thrd_mp.spec_index(thrd_ptr).view().exited.view(),
    ensures
        ({
            let prc_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc;
            &&& krnl.prc_mp.dom().contains(prc_ptr) && !krnl.prc_mp.spec_index(prc_ptr).view().zombie
            &&& !(krnl.prc_mp.spec_index(prc_ptr).view().state.view() is TablesEmptied) && !(krnl.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie)
        }),
{
    let prc_ptr = krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc;
    process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_objects_wf_at(krnl.prc_mp, prc_ptr); process_emptied_threads_wf_at(krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr);
}

/// The page-table invariants at one present table: its object invariant and the whole table's well-formedness.
pub(super) proof fn install_one_pagetable_wf_at(krnl: KernelK, pt_ptr: RwLockPageTableRoot)
    requires
        krnl.inv(),
        krnl.pt_mp.dom().contains(pt_ptr),
    ensures
        krnl.pt_mp.spec_index(pt_ptr).inv() && whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt_ptr).wf(),
{
    pagetable_objects_wf_at(krnl.pt_mp, pt_ptr); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pt_ptr);
}
}
