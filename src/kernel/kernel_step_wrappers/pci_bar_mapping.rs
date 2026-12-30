// Module group: `pagetable_l3_hidden`, `killed_owner_sets_empty`, `thread_quota_exchange`, `pci_bar_mapping`, `current_translation_frame`, `thread_pagetable_lock_modes`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
#[cfg(verus_keep_ghost)]
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};

// ---- pagetable_l3_hidden.rs ----
verus! {
/// Hiding the resolving L3 entry `(l4i, l3i)` of the page table of a live process drops the windows under it from the table's window locks. The L2 page that entry links has the window `(l4i, l3i, 0)`, so the owning process's projected window locks lose it and the user projection changes.
pub proof fn kernel_pagetable_l3_windows_removed_implies_u_neq(pre: &KernelK, post: &KernelK, pagetable: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index)
    requires
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        post.prc_mp == pre.prc_mp,
        pre.pt_mp.dom().contains(pagetable),
        post.pt_mp.dom().contains(pagetable),
        post.pt_mp.spec_index(pagetable).view().higher.prc_ptr == pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr,
        !pre.prc_mp.spec_index(pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr).view().zombie,
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).wf(),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).kernel_l4_end() <= l4i && pei_valid(l4i),
        pei_valid(l3i),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).spec_resolve_mapping_l3(l4i, l3i) is Some,
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks.remove_keys(
            whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks.dom().filter(|w: WindowVa| spec_v2l4index(w.va) == l4i && spec_v2l3index(w.va) == l3i)),
    ensures kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    let old_c = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable);
    let p = old_c.spec_resolve_mapping_l3(l4i, l3i)->0.addr;
    let rev = old_c.higher.l2_rev_mp.view().spec_index(p);
    let w = WindowVa { va: spec_index2va((l4i, l3i, 0usize, 0usize)) };
    let process = pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr;
    old_c.higher.wf_l4_at(l4i);
    old_c.l3_links_l2_wf_at(old_c.spec_resolve_mapping_l4(l4i)->0.addr, l3i);
    old_c.tables_reachable_wf_l2_at(p);
    old_c.higher.disjoint_l4_l3_implies_nonempty_l3_addr_unique_at(l4i, l3i, rev.0, rev.1);
    old_c.wf_window_locks_l2_entry_at(p, 0usize);
    old_c.wf_window_locks_va_at(w);
    spec_va_2m_valid_index_roundtrip(w.va);
    spec_index2va_injective();
    process_pagetable_wf_pagetable_at(pre.prc_mp, pre.pt_mp, pagetable);
    kernel_process_projection_at(pre, process);
    kernel_process_projection_at(post, process);
}
} // verus!

// ---- killed_owner_sets_empty.rs ----
verus! {
/// A container whose root process is removed owns no process: every owned process names it as its owning container, and a process in the map keeps that container's root process.
pub proof fn container_root_removed_implies_no_owned_processes(k: KernelK, c: RwLockContainerPtr)
    requires
        container_process_wf(k.ctn_mp, k.prc_mp),
        k.ctn_mp.dom().contains(c),
        k.ctn_mp.spec_index(c).view().root_prc_removed.view(),
    ensures k.ctn_mp.spec_index(c).view_ghost().owned_prcs.view().is_empty(),
{
    assert(k.ctn_mp.spec_index(c).view_ghost().owned_prcs.view() =~= Set::<RwLockProcessPtr>::empty()) by { reveal(container_process_wf); };
}
} // verus!

// ---- thread_quota_exchange.rs ----
verus! {
/// A transition that changes only page, allocator, and lock state besides one thread's 4K and 2M quotas projects to the U state with that thread's quotas set and the cpu's and thread's lock state and the cpu's op taken from `post`.
pub proof fn kernel_thread_quotas_exchanged_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, thread: RwLockThreadPtr, quota_4k: usize, quota_2m: usize)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.inv(),
        post.inv(),
        post.allc_4k_mp.dom() == pre.allc_4k_mp.dom(),
        post.allc_2m_mp.dom() == pre.allc_2m_mp.dom(),
        forall|allocator: RwLockPageAllocatorPtr| #![trigger post.allc_4k_mp.spec_index(allocator)] pre.allc_4k_mp.dom().contains(allocator) ==>
            post.allc_4k_mp.spec_index(allocator).quota == pre.allc_4k_mp.spec_index(allocator).quota,
        forall|allocator: RwLockPageAllocatorPtr| #![trigger post.allc_2m_mp.spec_index(allocator)] pre.allc_2m_mp.dom().contains(allocator) ==>
            post.allc_2m_mp.spec_index(allocator).quota == pre.allc_2m_mp.spec_index(allocator).quota,
        pre.thrd_mp.dom().contains(thread),
        *post == (KernelK { pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, allc_2m_mp: post.allc_2m_mp,
            cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, ..*pre }),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        post.cpu_arr.spec_index(cpu_id).view().being_killed() == pre.cpu_arr.spec_index(cpu_id).view().being_killed(),
        post.cpu_arr.spec_index(cpu_id).view().killer_info() == pre.cpu_arr.spec_index(cpu_id).view().killer_info(),
        forall|other: CpuId| #![trigger post.cpu_op.view().view().spec_index(other as int)] index_valid(NUM_CPUS, other) && other != cpu_id ==>
            post.cpu_op.view().view().spec_index(other as int) == pre.cpu_op.view().view().spec_index(other as int),
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thread),
        post.thrd_mp.spec_index(thread).being_killed() == pre.thrd_mp.spec_index(thread).being_killed(),
        post.thrd_mp.spec_index(thread).view() == (Thread { quota_4k, quota_2m, ..pre.thrd_mp.spec_index(thread).view() }),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let post_u = kernel_k_to_kernel_u(*post);
            post_u == (KernelU {
                cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU {
                    lock_state: post_u.cpu_arr[cpu_id as int].lock_state, op: post_u.cpu_arr[cpu_id as int].op, ..pre_u.cpu_arr[cpu_id as int]
                }),
                thrd_mp: pre_u.thrd_mp.insert(thread, ThreadU { lock_state: post_u.thrd_mp[thread].lock_state, quota_4k, quota_2m, ..pre_u.thrd_mp[thread] }),
                ..pre_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_projection_at(pre, cpu_id); kernel_cpu_projection_at(post, cpu_id);
    kernel_thread_projection_at(pre, thread); kernel_thread_projection_at(post, thread);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let cpu = pre_u.cpu_arr[cpu_id as int];
    let t = pre_u.thrd_mp[thread];
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU {
        lock_state: post_u.cpu_arr[cpu_id as int].lock_state, op: post_u.cpu_arr[cpu_id as int].op, ..cpu
    }), i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); } });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thread, ThreadU { lock_state: post_u.thrd_mp[thread].lock_state, quota_4k, quota_2m, ..t }),
        ptr => { if pre.thrd_mp.dom().contains(ptr) { kernel_thread_projection_at(pre, ptr); } if post.thrd_mp.dom().contains(ptr) { kernel_thread_projection_at(post, ptr); } thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, ptr); });
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp, ptr => {
        if pre.ctn_mp.dom().contains(ptr) {
            kernel_container_projection_at(pre, ptr); kernel_container_projection_at(post, ptr);
            container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, ptr);
        }
    });
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp, ptr => {
        if pre.prc_mp.dom().contains(ptr) { kernel_process_projection_at(pre, ptr); kernel_process_projection_at(post, ptr); }
    });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, ptr => {
        if pre.edp_mp.dom().contains(ptr) { kernel_endpoint_projection_at(pre, ptr); kernel_endpoint_projection_at(post, ptr); }
    });
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
}
}

// ---- pci_bar_mapping.rs ----
verus! {
/// In the projection, the 2M window `w` of the unlocked page table of the live process `prc_ptr` is unlocked when the table lists it: a
/// thread that holds a window holds the table too.
pub proof fn pagetable_unlocked_implies_projected_window_unlocked(krnl: &KernelK, prc_ptr: RwLockProcessPtr, w: WindowVa)
    requires
        pagetable_lower_wf(krnl.pt_mp, krnl.pt_lower.view()),
        pagetable_window_holders_hold_pagetable(krnl.pt_mp, krnl.pt_lower.view()),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.pt_mp.dom().contains(krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr),
        !krnl.pt_mp.spec_index(krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr).locked(),
    ensures
        ({
            let pagetable = kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].pt->Some_0;
            &&& kernel_k_to_kernel_u(*krnl).prc_mp[prc_ptr].pt is Some
            &&& pagetable.pt_window_locks.dom().contains(w) ==> pagetable.pt_window_locks[w] is Unlocked
        }),
{
    let pt = krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr;
    let e = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt);
    kernel_process_projection_at(krnl, prc_ptr);
    if e.lower.pt_window_locks.dom().contains(w) {
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pt); e.wf_window_locks_va_at(w); spec_va_2m_valid_index_roundtrip(w.va);
        pagetable_window_holders_hold_pagetable_at(krnl.pt_mp, krnl.pt_lower.view(), pt, spec_v2l4index(w.va), spec_v2l3index(w.va), spec_v2l2index(w.va),
            e.lower.l2_locking_thread(e.window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))->Write_thrd_id);
    }
}

/// Installing the present IO leaf of size `size` (4K or 2M) at `va` in page table `pagetable` of the live process together with
/// one more BAR mapping of its function `f` adds that leaf to the process's user mapping of that size and raises `f`'s
/// mapped-BAR-page count by one.
pub proof fn kernel_pci_bar_mapped_implies_u_step(pre: &KernelK, post: &KernelK, pagetable: RwLockPageTableRoot, va: VAddr, f: PciBdf, size: PageSize)
    requires
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        pre.pt_mp.dom().contains(pagetable),
        !pre.prc_mp.spec_index(pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr).view().zombie,
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..*pre }),
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable),
        post.pt_lower.view() == pre.pt_lower.view().insert(pagetable, post.pt_lower.view().spec_index(pagetable)),
        post.pt_mp.spec_index(pagetable).locking_thread() == pre.pt_mp.spec_index(pagetable).locking_thread(),
        post.pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { pci: post.pt_mp.spec_index(pagetable).view().higher.pci, ..pre.pt_mp.spec_index(pagetable).view().higher }),
        pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom().contains(f),
        post.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()
            == pre.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts().insert(f, (pre.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()[f] + 1) as nat),
        size is SZ4k ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k()
            == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().insert(va, whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k()[va]),
        size is SZ4k ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k()[va].present,
        !(size is SZ4k) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k(),
        size is SZ2m ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m()
            == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().insert(va, whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m()[va]),
        size is SZ2m ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m()[va].present,
        !(size is SZ2m) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_1g(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks,
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let prc_ptr = pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr;
            let p = a.prc_mp[prc_ptr];
            let t = p.pt->Some_0;
            let c = whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable);
            &&& a.prc_mp.dom().contains(prc_ptr)
            &&& p.pt is Some
            &&& t.pci_functions == pre.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                prc_mp: a.prc_mp.insert(prc_ptr, ProcessU {
                    pt: Some(PageTableU {
                        mapping_4k: if size is SZ4k { t.mapping_4k.insert(va, c.mapping_4k()[va]) } else { t.mapping_4k },
                        mapping_2m: if size is SZ2m { t.mapping_2m.insert(va, c.mapping_2m()[va]) } else { t.mapping_2m },
                        pci_functions: t.pci_functions.insert(f, (t.pci_functions[f] + 1) as nat), ..t
                    }), ..p
                }),
                ..a
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(process_pagetable_wf);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let prc_ptr = pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr;
    kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(post, prc_ptr);
    let p = a.prc_mp[prc_ptr];
    let t = p.pt->Some_0;
    let c = whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable);
    let new_t = PageTableU {
        mapping_4k: if size is SZ4k { t.mapping_4k.insert(va, c.mapping_4k()[va]) } else { t.mapping_4k },
        mapping_2m: if size is SZ2m { t.mapping_2m.insert(va, c.mapping_2m()[va]) } else { t.mapping_2m },
        pci_functions: t.pci_functions.insert(f, (t.pci_functions[f] + 1) as nat), ..t
    };
    if size is SZ4k {
        assert_maps_equal!(b.prc_mp[prc_ptr].pt->Some_0.mapping_4k, new_t.mapping_4k, v => {});
    } else if size is SZ2m {
        assert_maps_equal!(b.prc_mp[prc_ptr].pt->Some_0.mapping_2m, new_t.mapping_2m, v => {});
    }
    assert_maps_equal!(b.prc_mp, a.prc_mp.insert(prc_ptr, ProcessU { pt: Some(new_t), ..p }), q => {
        if pre.prc_mp.dom().contains(q) { kernel_process_projection_at(pre, q); kernel_process_projection_at(post, q); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
}

/// Removing the IO leaf of size `size` (4K or 2M) at `va`, which the user no longer sees, from page table `pagetable` of the live
/// process together with the BAR mapping `(va, size)` of its function `f` lowers only `f`'s mapped-BAR-page count, by one.
pub proof fn kernel_pci_bar_unmapped_implies_u_step(pre: &KernelK, post: &KernelK, pagetable: RwLockPageTableRoot, va: VAddr, f: PciBdf, size: PageSize)
    requires
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        pre.pt_mp.dom().contains(pagetable),
        !pre.prc_mp.spec_index(pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr).view().zombie,
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..*pre }),
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable),
        post.pt_lower.view() == pre.pt_lower.view().insert(pagetable, post.pt_lower.view().spec_index(pagetable)),
        post.pt_mp.spec_index(pagetable).locking_thread() == pre.pt_mp.spec_index(pagetable).locking_thread(),
        post.pt_mp.spec_index(pagetable).view().higher == (PageTableHigher { pci: post.pt_mp.spec_index(pagetable).view().higher.pci, ..pre.pt_mp.spec_index(pagetable).view().higher }),
        pre.pt_mp.spec_index(pagetable).view().higher.pci.view().dom().contains(f),
        pre.pt_mp.spec_index(pagetable).view().higher.pci.view()[f].contains((va, size)),
        post.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()
            == pre.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts().insert(f, (pre.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()[f] - 1) as nat),
        size is SZ4k ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().remove(va),
        size is SZ4k && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va) ==> !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k()[va].present,
        !(size is SZ4k) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k(),
        size is SZ2m ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().remove(va),
        size is SZ2m && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m().dom().contains(va) ==> !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m()[va].present,
        !(size is SZ2m) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_1g(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks,
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let prc_ptr = pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr;
            let p = a.prc_mp[prc_ptr];
            let t = p.pt->Some_0;
            &&& a.prc_mp.dom().contains(prc_ptr)
            &&& p.pt is Some
            &&& t.pci_functions == pre.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts()
            &&& t.pci_functions.dom().contains(f) && t.pci_functions[f] > 0
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                prc_mp: a.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU { pci_functions: t.pci_functions.insert(f, (t.pci_functions[f] - 1) as nat), ..t }), ..p }),
                ..a
            })
            &&& a != kernel_k_to_kernel_u(*post)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(process_pagetable_wf);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let prc_ptr = pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr;
    kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(post, prc_ptr);
    let p = a.prc_mp[prc_ptr];
    let t = p.pt->Some_0;
    let new_t = PageTableU { pci_functions: t.pci_functions.insert(f, (t.pci_functions[f] - 1) as nat), ..t };
    assert(t.pci_functions[f] > 0) by { broadcast use vstd::set::lemma_set_contains_len; };
    if size is SZ4k {
        assert_maps_equal!(b.prc_mp[prc_ptr].pt->Some_0.mapping_4k, t.mapping_4k, v => {});
    } else if size is SZ2m {
        assert_maps_equal!(b.prc_mp[prc_ptr].pt->Some_0.mapping_2m, t.mapping_2m, v => {});
    }
    assert_maps_equal!(b.prc_mp, a.prc_mp.insert(prc_ptr, ProcessU { pt: Some(new_t), ..p }), q => {
        if pre.prc_mp.dom().contains(q) { kernel_process_projection_at(pre, q); kernel_process_projection_at(post, q); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    assert(a != b) by { assert(b.prc_mp[prc_ptr].pt->Some_0.pci_functions[f] != t.pci_functions[f]); };
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
}

}

// ---- current_translation_frame.rs ----
verus! {
/// The `size` frame at `frame`, whose head page is `Owned4k`, `Owned2m` or `Owned1g` as `size` says, is named by no translation
/// a cpu may still use and by no IOTLB translation in the projection of `k`.
pub proof fn kernel_owned_page_implies_u_no_usable_translation_overlaps_frame(k: KernelK, size: PageSize, frame: PAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        ({
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            match size { PageSize::SZ4k => state is Owned4k, PageSize::SZ2m => state is Owned2m, PageSize::SZ1g => state is Owned1g }
        }),
    ensures kernel_u_no_usable_translation_overlaps_frame(kernel_k_to_kernel_u(k), size, frame),
{
    broadcast use kernel_owned_page_implies_u_usable_tlb_4k_entry_outside_frame_at, kernel_owned_page_implies_u_usable_tlb_2m_entry_outside_frame_at,
        kernel_owned_page_implies_u_usable_tlb_1g_entry_outside_frame_at, kernel_owned_page_implies_u_iotlb_4k_entry_outside_frame_at;
}

/// Point form of the CPU 4K clause of `kernel_owned_page_implies_u_no_usable_translation_overlaps_frame` at one cpu, PCID and VA:
/// a shown key is current or unmarked, so `cpu_tlb_wf` makes the translation a leaf of the dirty table, naming a `Mapped4k` page or an
/// `Unavailable` BAR page, while the frame's pages are its owned head and merged tails; a marked non-current key shows nothing.
broadcast proof fn kernel_owned_page_implies_u_usable_tlb_4k_entry_outside_frame_at(k: KernelK, frame: PAddr, c: CpuId, pcid: Pcid, va: VAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned4k || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned2m
            || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned1g,
    ensures
        #![trigger kernel_k_to_kernel_u(k).cpu_tlb[(c, pcid)].tlb_4k[va], k.pg_arr.spec_index(page_ptr2page_index(frame))]
        ({
            let u = kernel_k_to_kernel_u(k);
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
            index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb[(c, pcid)].tlb_4k.dom().contains(va)
                ==> !(frame < u.cpu_tlb[(c, pcid)].tlb_4k[va].addr + 0x1000 && u.cpu_tlb[(c, pcid)].tlb_4k[va].addr < end)
        }),
{
    let fidx = page_ptr2page_index(frame);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); hugepage_2m_wf_head_at(k.pg_arr, fidx); hugepage_1g_wf_head_at(k.pg_arr, fidx);
    if index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID {
        assert(k.cpu_tlb.view().dom().contains((c, pcid))) by { reveal(CpuTLB::inv); };
        kernel_cpu_tlb_projection_at(&k, (c, pcid));
        let shown = !k.pcid_needflush.spec_index(c, pcid).view().needflush || k.cpu_arr.spec_index(c).view().view().view().current_pcid == pcid;
        if shown && k.cpu_tlb.spec_index((c, pcid)).tlb_4k().dom().contains(va) {
            let idx = page_ptr2page_index(k.cpu_tlb.spec_index((c, pcid)).tlb_4k()[va].addr);
            kernel_inv_implies_cached_4k_translation_names_mapped_page_at(k, c, pcid, va);
            assert(PAGE_SZ_4K == 0x1000 && PAGE_SZ_2M == 0x200000 && PAGE_SZ_1G == 0x40000000) by (compute);
            hugepage_2m_wf_tail_forward_at(k.pg_arr, fidx, idx); hugepage_1g_wf_tail_forward_at(k.pg_arr, fidx, idx);
        }
    }
}

/// Point form of the CPU 2M clause of `kernel_owned_page_implies_u_no_usable_translation_overlaps_frame` at one cpu, PCID and VA:
/// the translation names a 2M-aligned `Mapped2m` head with `Merged2m` tails or a 2M BAR page of `Unavailable` 4K pages.
broadcast proof fn kernel_owned_page_implies_u_usable_tlb_2m_entry_outside_frame_at(k: KernelK, frame: PAddr, c: CpuId, pcid: Pcid, va: VAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned4k || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned2m
            || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned1g,
    ensures
        #![trigger kernel_k_to_kernel_u(k).cpu_tlb[(c, pcid)].tlb_2m[va], k.pg_arr.spec_index(page_ptr2page_index(frame))]
        ({
            let u = kernel_k_to_kernel_u(k);
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
            index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb[(c, pcid)].tlb_2m.dom().contains(va)
                ==> !(frame < u.cpu_tlb[(c, pcid)].tlb_2m[va].addr + 0x200000 && u.cpu_tlb[(c, pcid)].tlb_2m[va].addr < end)
        }),
{
    let fidx = page_ptr2page_index(frame);
    let state = k.pg_arr.spec_index(fidx).view().view().state;
    let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); hugepage_2m_wf_head_at(k.pg_arr, fidx); hugepage_1g_wf_head_at(k.pg_arr, fidx);
    if index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID {
        let pt = k.cpu_arr.spec_index(c).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
        assert(k.cpu_tlb.view().dom().contains((c, pcid))) by { reveal(CpuTLB::inv); };
        kernel_cpu_tlb_projection_at(&k, (c, pcid));
        let shown = !k.pcid_needflush.spec_index(c, pcid).view().needflush || k.cpu_arr.spec_index(c).view().view().view().current_pcid == pcid;
        if shown && k.cpu_tlb.spec_index((c, pcid)).tlb_2m().dom().contains(va) {
            let leaf = whole_pagetable(k.pt_mp, k.pt_lower.view(), pt).spec_nonempty_2m_l2(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va))->0;
            let idx = page_ptr2page_index(leaf.addr);
            kernel_inv_implies_cached_2m_translation_names_mapped_page_at(k, c, pcid, va, fidx);
            if leaf.perm.is_io {
                let bars = k.pci_bars.view();
                assert(PAGE_SZ_4K == 0x1000 && PAGE_SZ_2M == 0x200000 && PAGE_SZ_1G == 0x40000000) by (compute);
                if leaf.addr <= frame && frame < leaf.addr + 0x200000 {
                    assert(pci_bar_page(bars, frame)) by {
                        assert(bars[pci_bar_entry_of_page(bars, leaf.addr)->0].covering_4k_pages_contain(frame)) by { assert(PAGE_SZ_4K == 0x1000) by (compute); };
                    };
                    pci_bar_pages_unavailable_wf_at(bars, k.pg_arr, fidx);
                }
                if frame < leaf.addr && leaf.addr < end {
                    pci_bar_pages_unavailable_wf_at(bars, k.pg_arr, idx);
                }
            }
            hugepage_1g_wf_tail_forward_at(k.pg_arr, fidx, idx);
        }
    }
}

/// Point form of the CPU 1G clause of `kernel_owned_page_implies_u_no_usable_translation_overlaps_frame` at one cpu, PCID and VA:
/// the translation names a 1G-aligned `Mapped1g` head with `Merged1g` tails.
broadcast proof fn kernel_owned_page_implies_u_usable_tlb_1g_entry_outside_frame_at(k: KernelK, frame: PAddr, c: CpuId, pcid: Pcid, va: VAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned4k || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned2m
            || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned1g,
    ensures
        #![trigger kernel_k_to_kernel_u(k).cpu_tlb[(c, pcid)].tlb_1g[va], k.pg_arr.spec_index(page_ptr2page_index(frame))]
        ({
            let u = kernel_k_to_kernel_u(k);
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
            index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb[(c, pcid)].tlb_1g.dom().contains(va)
                ==> !(frame < u.cpu_tlb[(c, pcid)].tlb_1g[va].addr + 0x40000000 && u.cpu_tlb[(c, pcid)].tlb_1g[va].addr < end)
        }),
{
    let fidx = page_ptr2page_index(frame);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); hugepage_2m_wf_head_at(k.pg_arr, fidx); hugepage_1g_wf_head_at(k.pg_arr, fidx);
    if index_valid(NUM_CPUS, c) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID {
        assert(k.cpu_tlb.view().dom().contains((c, pcid))) by { reveal(CpuTLB::inv); };
        kernel_cpu_tlb_projection_at(&k, (c, pcid));
        let shown = !k.pcid_needflush.spec_index(c, pcid).view().needflush || k.cpu_arr.spec_index(c).view().view().view().current_pcid == pcid;
        if shown && k.cpu_tlb.spec_index((c, pcid)).tlb_1g().dom().contains(va) {
            kernel_inv_implies_cached_1g_translation_names_mapped_page_at(k, c, pcid, va, fidx);
        }
    }
}

/// Point form of the IOTLB clause of `kernel_owned_page_implies_u_no_usable_translation_overlaps_frame` at one domain and IOVA:
/// the translation names a `Mapped4k` page of the IOMMU table attached at the domain's B/D/F `pci_bdf_of_did(did)`.
broadcast proof fn kernel_owned_page_implies_u_iotlb_4k_entry_outside_frame_at(k: KernelK, frame: PAddr, did: VtdDomainId, va: VAddr)
    requires
        k.inv(),
        page_ptr_valid(frame),
        k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned4k || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned2m
            || k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state is Owned1g,
    ensures
        #![trigger kernel_k_to_kernel_u(k).iommu_tlb[did].tlb_4k[va], k.pg_arr.spec_index(page_ptr2page_index(frame))]
        ({
            let u = kernel_k_to_kernel_u(k);
            let state = k.pg_arr.spec_index(page_ptr2page_index(frame)).view().view().state;
            let end = frame + if state is Owned4k { 0x1000int } else if state is Owned2m { 0x200000int } else { 0x40000000int };
            u.iommu_tlb.dom().contains(did) && u.iommu_tlb[did].tlb_4k.dom().contains(va) ==> !(frame < u.iommu_tlb[did].tlb_4k[va].addr + 0x1000 && u.iommu_tlb[did].tlb_4k[va].addr < end)
        }),
{
    let fidx = page_ptr2page_index(frame);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip(); hugepage_2m_wf_head_at(k.pg_arr, fidx); hugepage_1g_wf_head_at(k.pg_arr, fidx);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&k);
    if k.iommu_tlb.view().dom().contains(did) && k.iommu_tlb.spec_index(did).tlb_4k().dom().contains(va) {
        let idx = page_ptr2page_index(k.iommu_tlb.spec_index(did).tlb_4k()[va].addr);
        assert(vtd_domain_id_valid(did)) by { reveal(IommuTLB::inv); };
        kernel_inv_implies_iotlb_translation_names_mapped_4k_page_at(k, did, va);
        hugepage_2m_wf_tail_forward_at(k.pg_arr, fidx, idx); hugepage_1g_wf_tail_forward_at(k.pg_arr, fidx, idx);
    }
}
}

// ---- thread_pagetable_lock_modes.rs ----
verus! {
/// Changing the lock mode of the thread `locked`, the lock mode and 2M window locks of the page table `table` of the live process
/// `prc_ptr` with its mappings kept, and the progress of another thread `thread` changes in the complete projection only that thread's
/// lock mode, that table's lock mode and window locks, and `thread`'s progress.
pub proof fn kernel_thread_and_pagetable_lock_modes_and_progress_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, locked: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, table: RwLockPageTableRoot, thread: RwLockThreadPtr,
)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == table,
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        post.pt_mp.unchanged_except(&pre.pt_mp, table),
        post.pt_lower.view() == pre.pt_lower.view().insert(table, post.pt_lower.view().spec_index(table)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_1g(),
        post.pt_mp.spec_index(table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(table).view().higher.pci.mapping_counts(),
        locked != thread,
        pre.thrd_mp.dom().contains(locked),
        pre.thrd_mp.dom().contains(thread),
        post.thrd_mp.dom() == pre.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] pre.thrd_mp.dom().contains(t) && t != locked && t != thread ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t),
        post.thrd_mp.spec_index(locked).view() == pre.thrd_mp.spec_index(locked).view(),
        post.thrd_mp.spec_index(locked).being_killed() == pre.thrd_mp.spec_index(locked).being_killed(),
        post.thrd_mp.spec_index(thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress, ..pre.thrd_mp.spec_index(thread).view() }),
        post.thrd_mp.spec_index(thread).locking_thread() == pre.thrd_mp.spec_index(thread).locking_thread(),
        post.thrd_mp.spec_index(thread).being_killed() == pre.thrd_mp.spec_index(thread).being_killed(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let t = a.prc_mp[prc_ptr].pt->Some_0;
            &&& a.thrd_mp.dom().contains(locked) && a.thrd_mp.dom().contains(thread)
            &&& a.thrd_mp[locked].lock_state == pre.thrd_mp.spec_index(locked).lock_state_u()
            &&& a.thrd_mp[thread].syscall_progress == pre.thrd_mp.spec_index(thread).view().syscall_progress.view()
            &&& a.prc_mp.dom().contains(prc_ptr) && a.prc_mp[prc_ptr].pt is Some
            &&& t.lock_state == pre.pt_mp.spec_index(table).lock_state_u()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                thrd_mp: a.thrd_mp.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thrd_mp[thread] })
                    .insert(locked, ThreadU { lock_state: post.thrd_mp.spec_index(locked).lock_state_u(), ..a.thrd_mp[locked] }),
                prc_mp: a.prc_mp.insert(prc_ptr, ProcessU {
                    pt: Some(PageTableU { lock_state: post.pt_mp.spec_index(table).lock_state_u(), pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pt_window_locks, ..t }),
                    ..a.prc_mp[prc_ptr]
                }),
                ..a
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let t = a.prc_mp[prc_ptr].pt->Some_0;
    kernel_thread_projection_at(pre, locked); kernel_thread_projection_at(pre, thread);
    assert_maps_equal!(b.thrd_mp, a.thrd_mp.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thrd_mp[thread] })
        .insert(locked, ThreadU { lock_state: post.thrd_mp.spec_index(locked).lock_state_u(), ..a.thrd_mp[locked] }), p => {
            if p != thread && p != locked && post.thrd_mp.dom().contains(p) && pre.thrd_mp.dom().contains(p) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, p); } else {
            if pre.thrd_mp.dom().contains(p) { kernel_thread_projection_at(pre, p); kernel_thread_projection_at(post, p); }
            }
        });
    process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); kernel_pagetable_mappings_projection_at(pre, prc_ptr);
    assert_maps_equal!(b.prc_mp, a.prc_mp.insert(prc_ptr, ProcessU {
        pt: Some(PageTableU { lock_state: post.pt_mp.spec_index(table).lock_state_u(), pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pt_window_locks, ..t }),
        ..a.prc_mp[prc_ptr]
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p); } reveal(process_pagetable_wf);
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
}
} // verus!
