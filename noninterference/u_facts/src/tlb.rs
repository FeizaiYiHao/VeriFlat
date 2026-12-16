use vstd::prelude::*;
use veriflat_kernel_core::*;
use crate::ownership::*;

verus! {
/// The translations of size `size` that `tlb` caches.
pub open spec fn single_tlb_entries_of_size(tlb: SingleTLB, size: PageSize) -> Map<VAddr, TLBEntry> {
    match size {
        PageSize::SZ4k => tlb.tlb_4k,
        PageSize::SZ2m => tlb.tlb_2m,
        PageSize::SZ1g => tlb.tlb_1g,
    }
}

/// The page state of a page that page-table leaves of size `size` map.
pub open spec fn mapped_page_state_of_size(size: PageSize) -> PageState {
    match size {
        PageSize::SZ4k => PageState::Mapped4k,
        PageSize::SZ2m => PageState::Mapped2m,
        PageSize::SZ1g => PageState::Mapped1g,
    }
}

/// The frame `frame` that a leaf of size `size` at `va` of the page table `pt` of `krnl` names is a page of BAR memory (a 4K
/// BAR page or a 2M BAR chunk), or a page of the page array in the mapped state of that size whose mappings list `(pt, va)`.
pub open spec fn kernel_frame_mapped_by_pagetable_at(krnl: KernelK, pt: RwLockPageTableRoot, size: PageSize, va: VAddr, frame: PAddr) -> bool {
    let pg = page_ptr2page_index(frame);
    ||| size is SZ4k && pci_bar_page(krnl.pci_bars.view(), frame)
    ||| size is SZ2m && pci_bar_2m_page(krnl.pci_bars.view(), frame)
    ||| {
        &&& index_valid(NUM_PAGES, pg) && page_index2page_ptr(pg) == frame
        &&& krnl.pg_arr.spec_index(pg).view().view().state == mapped_page_state_of_size(size)
        &&& krnl.pg_arr.spec_index(pg).view().view().mappings().contains((pt, va))
    }
}

/// For every valid cpu running a process with a non-default PCID and a page table, every translation the cpu's TLB caches
/// under that PCID at a VA where the table has a present leaf of the same size names that leaf's frame, write and
/// execute-disable bits.
#[verifier::opaque]
pub open spec fn kernel_u_current_tlb_matches_present_wf(u: KernelU) -> bool {
    forall|c: CpuId| #![trigger u.cpu_arr[c as int].current_prc] index_valid(NUM_CPUS, c) && u.cpu_arr[c as int].current_prc is Some ==> {
        let p = u.cpu_arr[c as int].current_prc->Some_0;
        let tlb = u.cpu_tlb[(c, u.prc_mp[p].pcid)];
        let table = u.prc_mp[p].pt->Some_0;
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pcid != KERNEL_DEFAULT_PCID && u.prc_mp[p].pt is Some ==> {
            &&& forall|va: VAddr| #![trigger tlb.tlb_4k[va]] tlb.tlb_4k.dom().contains(va) && table.mapping_4k.dom().contains(va) ==> spec_tlb_entry_equal_to_map_entry(tlb.tlb_4k[va], table.mapping_4k[va])
            &&& forall|va: VAddr| #![trigger tlb.tlb_2m[va]] tlb.tlb_2m.dom().contains(va) && table.mapping_2m.dom().contains(va) ==> spec_tlb_entry_equal_to_map_entry(tlb.tlb_2m[va], table.mapping_2m[va])
            &&& forall|va: VAddr| #![trigger tlb.tlb_1g[va]] tlb.tlb_1g.dom().contains(va) && table.mapping_1g.dom().contains(va) ==> spec_tlb_entry_equal_to_map_entry(tlb.tlb_1g[va], table.mapping_1g[va])
        }
    }
}

/// For a valid cpu `c` whose user record runs process `p`, the kernel's recorded current PCID of `c` is `p`'s PCID, `c`'s
/// current page table and the dirty-bitmap slot of that PCID both name `p`'s page table, and `p`'s user page table is the
/// user view of that table.
pub proof fn kernel_inv_implies_current_pcid_names_current_pagetable(krnl: &KernelK, c: CpuId)
    requires krnl.inv(), index_valid(NUM_CPUS, c), kernel_k_to_kernel_u(*krnl).cpu_arr[c as int].current_prc is Some,
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let p = u.cpu_arr[c as int].current_prc->Some_0;
            let cpu = krnl.cpu_arr.spec_index(c).view().view();
            let pt = krnl.prc_mp.spec_index(p).view().pt_ptr;
            &&& u.prc_mp.dom().contains(p) && krnl.prc_mp.dom().contains(p)
            &&& cpu.view().current_prc == Some(p)
            &&& cpu.view().current_pcid == u.prc_mp[p].pcid && pcid_valid(u.prc_mp[p].pcid)
            &&& cpu.view().current_pt == Some(pt)
            &&& cpu.tlb_dirty_map().spec_index(u.prc_mp[p].pcid) is Some && cpu.tlb_dirty_map().spec_index(u.prc_mp[p].pcid)->Some_0.pt_ptr == pt
            &&& krnl.pt_mp.dom().contains(pt)
            &&& u.prc_mp[p].pt == Some(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).to_u(krnl.pt_mp.spec_index(pt).lock_state_u()))
        }),
{
    reveal(kernel_k_to_kernel_u);
    let p = kernel_k_to_kernel_u(*krnl).cpu_arr[c as int].current_prc->Some_0;
    process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, c);
    process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, p);
    cpu_hw_cr3_pcid_wf_at(krnl.cpu_hw_cr3_pcid, krnl.cpu_arr, krnl.pcid_needflush, krnl.cpu_op.view().view(), c);
}

/// For a valid cpu `c` running process `p` with a non-default PCID, the TLB of `c` under that PCID caches only non-empty
/// leaves of `p`'s well-formed page table, present or hidden, with their frame and permissions.
pub proof fn kernel_inv_implies_current_tlb_subset_of_whole_pagetable(krnl: &KernelK, c: CpuId)
    requires
        krnl.inv(), index_valid(NUM_CPUS, c), kernel_k_to_kernel_u(*krnl).cpu_arr[c as int].current_prc is Some,
        kernel_k_to_kernel_u(*krnl).prc_mp[kernel_k_to_kernel_u(*krnl).cpu_arr[c as int].current_prc->Some_0].pcid != KERNEL_DEFAULT_PCID,
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let p = u.cpu_arr[c as int].current_prc->Some_0;
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), krnl.prc_mp.spec_index(p).view().pt_ptr);
            &&& table.wf()
            &&& u.cpu_tlb[(c, u.prc_mp[p].pcid)] == krnl.cpu_tlb.spec_index((c, u.prc_mp[p].pcid))
            &&& single_tlb_subset_of_whole_pagetable(krnl.cpu_tlb.spec_index((c, u.prc_mp[p].pcid)), table)
        }),
{
    kernel_inv_implies_current_pcid_names_current_pagetable(krnl, c);
    let u = kernel_k_to_kernel_u(*krnl);
    let p = u.cpu_arr[c as int].current_prc->Some_0;
    let pt = krnl.prc_mp.spec_index(p).view().pt_ptr;
    pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pt);
    reveal(kernel_k_to_kernel_u);
    reveal(cpu_tlb_wf);
    reveal(CpuTLB::inv);
    let pcid = u.prc_mp[p].pcid;
    assert(krnl.cpu_tlb.view().dom().contains((c, pcid)));
    assert(cpu_tlb_usable(*krnl, (c, pcid)) == krnl.cpu_tlb.view()[(c, pcid)]);
}

/// The user projection of a well-formed kernel satisfies `kernel_u_current_tlb_matches_present_wf`.
pub proof fn kernel_inv_implies_u_current_tlb_matches_present_wf(krnl: &KernelK)
    requires krnl.inv(),
    ensures kernel_u_current_tlb_matches_present_wf(kernel_k_to_kernel_u(*krnl)),
{
    let u = kernel_k_to_kernel_u(*krnl);
    reveal(kernel_u_current_tlb_matches_present_wf);
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int].current_prc] index_valid(NUM_CPUS, c) && u.cpu_arr[c as int].current_prc is Some implies {
        let p = u.cpu_arr[c as int].current_prc->Some_0;
        let tlb = u.cpu_tlb[(c, u.prc_mp[p].pcid)];
        let table = u.prc_mp[p].pt->Some_0;
        u.prc_mp.dom().contains(p) && u.prc_mp[p].pcid != KERNEL_DEFAULT_PCID && u.prc_mp[p].pt is Some ==> {
            &&& forall|va: VAddr| #![trigger tlb.tlb_4k[va]] tlb.tlb_4k.dom().contains(va) && table.mapping_4k.dom().contains(va) ==> spec_tlb_entry_equal_to_map_entry(tlb.tlb_4k[va], table.mapping_4k[va])
            &&& forall|va: VAddr| #![trigger tlb.tlb_2m[va]] tlb.tlb_2m.dom().contains(va) && table.mapping_2m.dom().contains(va) ==> spec_tlb_entry_equal_to_map_entry(tlb.tlb_2m[va], table.mapping_2m[va])
            &&& forall|va: VAddr| #![trigger tlb.tlb_1g[va]] tlb.tlb_1g.dom().contains(va) && table.mapping_1g.dom().contains(va) ==> spec_tlb_entry_equal_to_map_entry(tlb.tlb_1g[va], table.mapping_1g[va])
        }
    } by {
        let p = u.cpu_arr[c as int].current_prc->Some_0;
        let pcid = u.prc_mp[p].pcid;
        if pcid != KERNEL_DEFAULT_PCID {
            kernel_inv_implies_current_pcid_names_current_pagetable(krnl, c);
            kernel_inv_implies_current_tlb_subset_of_whole_pagetable(krnl, c);
            let pt = krnl.prc_mp.spec_index(p).view().pt_ptr;
            let whole = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt);
            let tlb = u.cpu_tlb[(c, pcid)];
            let table = whole.to_u(krnl.pt_mp.spec_index(pt).lock_state_u());
            assert forall|va: VAddr| #![trigger tlb.tlb_4k[va]] tlb.tlb_4k.dom().contains(va) && table.mapping_4k.dom().contains(va)
                implies spec_tlb_entry_equal_to_map_entry(tlb.tlb_4k[va], table.mapping_4k[va]) by {
                assert(tlb.tlb_4k().dom().contains(va));
                spec_va_4k_valid_index_roundtrip(va);
                whole.wf_mapping_4k_at(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
                whole.spec_resolve_mapping_4k_l1_some_implies_spec_nonempty_4k_l1_eq(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
            };
            assert forall|va: VAddr| #![trigger tlb.tlb_2m[va]] tlb.tlb_2m.dom().contains(va) && table.mapping_2m.dom().contains(va)
                implies spec_tlb_entry_equal_to_map_entry(tlb.tlb_2m[va], table.mapping_2m[va]) by {
                assert(tlb.tlb_2m().dom().contains(va));
                spec_va_2m_valid_index_roundtrip(va);
                whole.wf_mapping_2m_at(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
                whole.spec_resolve_mapping_2m_l2_some_implies_spec_nonempty_2m_l2_eq(spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va));
            };
            assert forall|va: VAddr| #![trigger tlb.tlb_1g[va]] tlb.tlb_1g.dom().contains(va) && table.mapping_1g.dom().contains(va)
                implies spec_tlb_entry_equal_to_map_entry(tlb.tlb_1g[va], table.mapping_1g[va]) by {
                assert(tlb.tlb_1g().dom().contains(va));
                spec_va_1g_valid_index_roundtrip(va);
                whole.higher.wf_mapping_1g_at(spec_v2l4index(va), spec_v2l3index(va));
                whole.higher.spec_nonempty_l4_resolves_implies_spec_nonempty_1g_l3_eq_resolve(spec_v2l4index(va), spec_v2l3index(va));
            };
        }
    };
}

/// For a valid cpu `c` running process `p` with a non-default PCID, an entry of size `size` at `va` that `c`'s TLB caches
/// under that PCID names a frame mapped by a leaf of `p`'s page table at `va`, present or hidden: a BAR page or chunk, or a
/// page in the mapped state of that size whose mappings list `(p's page table, va)`.
pub proof fn kernel_inv_implies_usable_tlb_entry_names_mapped_page(krnl: &KernelK, c: CpuId, size: PageSize, va: VAddr)
    requires
        krnl.inv(), index_valid(NUM_CPUS, c), kernel_k_to_kernel_u(*krnl).cpu_arr[c as int].current_prc is Some,
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let p = u.cpu_arr[c as int].current_prc->Some_0;
            &&& u.prc_mp[p].pcid != KERNEL_DEFAULT_PCID
            &&& single_tlb_entries_of_size(u.cpu_tlb[(c, u.prc_mp[p].pcid)], size).dom().contains(va)
        }),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let p = u.cpu_arr[c as int].current_prc->Some_0;
            let frame = single_tlb_entries_of_size(u.cpu_tlb[(c, u.prc_mp[p].pcid)], size)[va].addr;
            kernel_frame_mapped_by_pagetable_at(*krnl, krnl.prc_mp.spec_index(p).view().pt_ptr, size, va, frame)
        }),
{
    kernel_inv_implies_current_pcid_names_current_pagetable(krnl, c);
    kernel_inv_implies_current_tlb_subset_of_whole_pagetable(krnl, c);
    let u = kernel_k_to_kernel_u(*krnl);
    let p = u.cpu_arr[c as int].current_prc->Some_0;
    let pt = krnl.prc_mp.spec_index(p).view().pt_ptr;
    let whole = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt);
    let tlb = krnl.cpu_tlb.spec_index((c, u.prc_mp[p].pcid));
    let bars = krnl.pci_bars.view();
    let (l4i, l3i, l2i, l1i) = (spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
    match size {
        PageSize::SZ4k => {
            assert(tlb.tlb_4k().dom().contains(va));
            spec_va_4k_valid_index_roundtrip(va);
            let leaf = whole.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0;
            if leaf.perm.is_io { pagetable_pci_mappings_wf_nonempty_4k_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, l4i, l3i, l2i, l1i); } else {
                mapped_4k_page_pagetable_wf_nonempty_leaf_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, l4i, l3i, l2i, l1i);
                mapped_4k_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, page_ptr2page_index(leaf.addr), pt, va);
            }
        },
        PageSize::SZ2m => {
            assert(tlb.tlb_2m().dom().contains(va));
            spec_va_2m_valid_index_roundtrip(va);
            let leaf = whole.spec_nonempty_2m_l2(l4i, l3i, l2i)->0;
            if leaf.perm.is_io { pagetable_pci_mappings_wf_nonempty_2m_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, l4i, l3i, l2i); } else {
                mapped_2m_page_pagetable_wf_nonempty_leaf_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, l4i, l3i, l2i);
                mapped_2m_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, page_ptr2page_index(leaf.addr), pt, va);
            }
        },
        PageSize::SZ1g => {
            assert(tlb.tlb_1g().dom().contains(va));
            spec_va_1g_valid_index_roundtrip(va);
            let leaf = whole.spec_nonempty_1g_l3(l4i, l3i)->0;
            mapped_1g_page_pagetable_wf_nonempty_leaf_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, l4i, l3i);
            mapped_1g_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, page_ptr2page_index(leaf.addr), pt, va);
        },
    }
}

/// An entry of size `size` at `va` that the user projection shows under a non-default PCID `pcid` of cpu `c`, current or not,
/// is the kernel's cached entry there and names a frame mapped by a leaf at `va` of the page table that `c`'s dirty map records
/// for `pcid`, present or hidden: a BAR page or chunk, or a page in the mapped state of that size whose mappings list
/// `(that table, va)`, never a free page.
pub proof fn kernel_inv_implies_u_cpu_tlb_entry_names_mapped_page(krnl: &KernelK, c: CpuId, pcid: Pcid, size: PageSize, va: VAddr)
    requires
        krnl.inv(), kernel_k_to_kernel_u(*krnl).cpu_tlb.dom().contains((c, pcid)), pcid != KERNEL_DEFAULT_PCID,
        single_tlb_entries_of_size(kernel_k_to_kernel_u(*krnl).cpu_tlb[(c, pcid)], size).dom().contains(va),
    ensures
        ({
            let dirty = krnl.cpu_arr.spec_index(c).view().view().tlb_dirty_map().spec_index(pcid);
            let frame = single_tlb_entries_of_size(kernel_k_to_kernel_u(*krnl).cpu_tlb[(c, pcid)], size)[va].addr;
            &&& index_valid(NUM_CPUS, c) && pcid_valid(pcid)
            &&& kernel_k_to_kernel_u(*krnl).cpu_tlb[(c, pcid)] == krnl.cpu_tlb.spec_index((c, pcid))
            &&& dirty is Some && krnl.pt_mp.dom().contains(dirty->Some_0.pt_ptr)
            &&& kernel_frame_mapped_by_pagetable_at(*krnl, dirty->Some_0.pt_ptr, size, va, frame)
        }),
{
    reveal(kernel_k_to_kernel_u);
    reveal(CpuTLB::inv);
    kernel_cpu_tlb_projection_at(krnl, (c, pcid));
    let tlb = krnl.cpu_tlb.spec_index((c, pcid));
    let pt = krnl.cpu_arr.spec_index(c).view().view().tlb_dirty_map().spec_index(pcid)->Some_0.pt_ptr;
    let whole = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt);
    let bars = krnl.pci_bars.view();
    let (l4i, l3i, l2i, l1i) = (spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
    reveal(cpu_tlb_wf);
    cpu_tlb_wf_at(krnl.cpu_tlb, krnl.pt_mp, krnl.pt_lower.view(), krnl.cpu_arr, krnl.pcid_needflush, c, pcid);
    cpu_dirty_map_wf_nonempty_cache_at(krnl.prc_mp, krnl.pt_mp, krnl.cpu_arr, krnl.pcid_needflush, krnl.cpu_tlb, c, pcid);
    pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pt);
    match size {
        PageSize::SZ4k => {
            assert(tlb.tlb_4k().dom().contains(va));
            spec_va_4k_valid_index_roundtrip(va);
            let leaf = whole.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0;
            if leaf.perm.is_io { pagetable_pci_mappings_wf_nonempty_4k_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, l4i, l3i, l2i, l1i); } else {
                mapped_4k_page_pagetable_wf_nonempty_leaf_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, l4i, l3i, l2i, l1i);
                mapped_4k_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, page_ptr2page_index(leaf.addr), pt, va);
            }
        },
        PageSize::SZ2m => {
            assert(tlb.tlb_2m().dom().contains(va));
            spec_va_2m_valid_index_roundtrip(va);
            let leaf = whole.spec_nonempty_2m_l2(l4i, l3i, l2i)->0;
            if leaf.perm.is_io { pagetable_pci_mappings_wf_nonempty_2m_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, l4i, l3i, l2i); } else {
                mapped_2m_page_pagetable_wf_nonempty_leaf_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, l4i, l3i, l2i);
                mapped_2m_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, page_ptr2page_index(leaf.addr), pt, va);
            }
        },
        PageSize::SZ1g => {
            assert(tlb.tlb_1g().dom().contains(va));
            spec_va_1g_valid_index_roundtrip(va);
            let leaf = whole.spec_nonempty_1g_l3(l4i, l3i)->0;
            mapped_1g_page_pagetable_wf_nonempty_leaf_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, l4i, l3i);
            mapped_1g_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, page_ptr2page_index(leaf.addr), pt, va);
        },
    }
}

/// A 4K entry at `iova` that the IOTLB caches for a domain `did` it holds names a page in the Mapped4k state whose IOMMU
/// mappings list `(it, iova)`, where `it` is the IOMMU table of the process owning the B/D/F that anchors `did`, which
/// carries `did`.
pub proof fn kernel_inv_implies_iotlb_entry_names_iommu_mapped_page(krnl: &KernelK, did: VtdDomainId, iova: VAddr)
    requires krnl.inv(), kernel_k_to_kernel_u(*krnl).iommu_tlb.dom().contains(did), kernel_k_to_kernel_u(*krnl).iommu_tlb[did].tlb_4k.dom().contains(iova),
    ensures
        ({
            let irt = krnl.irt.view();
            let anchor = pci_bdf_of_did(did);
            let owner = irt.spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0;
            let it = krnl.prc_mp.spec_index(owner).view().it_ptr->Some_0;
            let frame = kernel_k_to_kernel_u(*krnl).iommu_tlb[did].tlb_4k[iova].addr;
            let pg = page_ptr2page_index(frame);
            &&& vtd_domain_id_valid(did) && pci_bdf_valid(anchor.0, anchor.1, anchor.2) && irt.spec_index_iommu_did(anchor.0, anchor.1, anchor.2) == Some(did)
            &&& irt.spec_index_owner(anchor.0, anchor.1, anchor.2) is Some && krnl.prc_mp.dom().contains(owner) && krnl.prc_mp.spec_index(owner).view().it_ptr is Some
            &&& krnl.it_mp.dom().contains(it) && krnl.it_mp.spec_index(it).view().did == Some(did)
            &&& index_valid(NUM_PAGES, pg) && page_index2page_ptr(pg) == frame
            &&& krnl.pg_arr.spec_index(pg).view().view().state == PageState::Mapped4k
            &&& krnl.pg_arr.spec_index(pg).view().view().iommu_mappings().contains((it, iova))
        }),
{
    reveal(kernel_k_to_kernel_u);
    reveal(iommu_tlb_wf);
    reveal(process_iommu_root_table_wf);
    reveal(page_mappings_iommu_table_wf);
    reveal(IommuTLB::inv);
    let irt = krnl.irt.view();
    let anchor = pci_bdf_of_did(did);
    assert(pci_bdf_valid(anchor.0, anchor.1, anchor.2)) by (nonlinear_arith) requires vtd_domain_id_valid(did), anchor == pci_bdf_of_did(did);
    assert(krnl.iommu_tlb.spec_index(did).tlb_4k().dom().contains(iova));
    irt.wf_context_entry_at(anchor.0, anchor.1, anchor.2);
    process_iommu_root_table_wf_function_at(irt, krnl.prc_mp, krnl.it_mp, anchor.0, anchor.1, anchor.2);
    let owner = irt.spec_index_owner(anchor.0, anchor.1, anchor.2)->Some_0;
    let it = krnl.prc_mp.spec_index(owner).view().it_ptr->Some_0;
    assert(krnl.it_mp.spec_index(it).view().mapping_4k().contains_key(iova));
    iommu_table_objects_wf_at(krnl.it_mp, it); page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
    let pg = page_ptr2page_index(krnl.it_mp.spec_index(it).view().mapping_4k().spec_index(iova).addr);
    assert(krnl.pg_arr.spec_index(pg).view().view().iommu_mappings().contains((it, iova)));
}

/// An Off cpu shows no translation under a non-default PCID.
#[verifier::opaque]
pub open spec fn kernel_u_off_cpu_tlb_empty_wf(u: KernelU) -> bool {
    forall|c: CpuId, pcid: Pcid, size: PageSize, va: VAddr| #![trigger single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size).dom().contains(va), u.cpu_arr[c as int].state]
        index_valid(NUM_CPUS, c) && u.cpu_arr[c as int].state is Off && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.dom().contains((c, pcid))
            ==> !single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size).dom().contains(va)
}

/// The user projection of a well-formed kernel satisfies `kernel_u_off_cpu_tlb_empty_wf`: an entry shown under a non-default
/// PCID needs a dirty record for it, and an Off cpu has none.
pub proof fn kernel_inv_implies_u_off_cpu_tlb_empty_wf(krnl: &KernelK)
    requires krnl.inv(),
    ensures kernel_u_off_cpu_tlb_empty_wf(kernel_k_to_kernel_u(*krnl)),
{
    let u = kernel_k_to_kernel_u(*krnl);
    reveal(kernel_u_off_cpu_tlb_empty_wf);
    assert forall|c: CpuId, pcid: Pcid, size: PageSize, va: VAddr| #![trigger single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size).dom().contains(va), u.cpu_arr[c as int].state]
        index_valid(NUM_CPUS, c) && u.cpu_arr[c as int].state is Off && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.dom().contains((c, pcid))
        implies !single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size).dom().contains(va) by {
        if single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size).dom().contains(va) {
            kernel_inv_implies_u_cpu_tlb_entry_names_mapped_page(krnl, c, pcid, size, va);
            cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), c);
            reveal(kernel_k_to_kernel_u);
            assert(krnl.cpu_arr.spec_index(c).view().view().wf());
        }
    };
}

/// The number of bytes of a page of size `size`.
pub open spec fn page_size_byte_count(size: PageSize) -> int {
    match size {
        PageSize::SZ4k => 0x1000,
        PageSize::SZ2m => 0x200000,
        PageSize::SZ1g => 0x40000000,
    }
}

/// The TLB map is keyed by exactly the valid cpus and the valid PCIDs.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_tlb_keys_valid_wf(u: KernelU) -> bool {
    forall|c: CpuId, pcid: Pcid| #![trigger u.cpu_tlb.dom().contains((c, pcid))] u.cpu_tlb.dom().contains((c, pcid)) <==> index_valid(NUM_CPUS, c) && pcid_valid(pcid)
}

/// The user projection of a well-formed kernel satisfies `kernel_u_cpu_tlb_keys_valid_wf`: it shows a TLB for every key of the
/// kernel's TLB map, whose keys are the valid pairs.
pub proof fn kernel_inv_implies_u_cpu_tlb_keys_valid_wf(krnl: &KernelK)
    requires krnl.inv(),
    ensures kernel_u_cpu_tlb_keys_valid_wf(kernel_k_to_kernel_u(*krnl)),
{
    reveal(kernel_u_cpu_tlb_keys_valid_wf); reveal(kernel_k_to_kernel_u); reveal(CpuTLB::inv);
    let u = kernel_k_to_kernel_u(*krnl);
    assert forall|c: CpuId, pcid: Pcid| #![trigger u.cpu_tlb.dom().contains((c, pcid))] u.cpu_tlb.dom().contains((c, pcid)) <==> index_valid(NUM_CPUS, c) && pcid_valid(pcid) by {
        assert(u.cpu_tlb.dom().contains((c, pcid)) == krnl.cpu_tlb.view().dom().contains((c, pcid)));
    };
}

/// A translation that a valid cpu shows under a non-default PCID and that overlaps a BAR page names a page of a BAR whose
/// function is owned, in the root table, by a live process of the cpu's container.
#[verifier::opaque]
pub open spec fn kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf(u: KernelU) -> bool {
    forall|c: CpuId, pcid: Pcid, size: PageSize, va: VAddr, q: PAddr| #![trigger single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size)[va], pci_bar_page(u.pci_bars, q)]
        index_valid(NUM_CPUS, c) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.dom().contains((c, pcid)) && single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size).dom().contains(va)
            && pci_bar_page(u.pci_bars, q) && q < single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size)[va].addr + page_size_byte_count(size)
            && single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size)[va].addr < q + 0x1000 ==> {
            let f = pci_bar_function_of_page(u.pci_bars, q)->0;
            let o = u.iommu_root_table.owners[f.0 as int][f.1 as int][f.2 as int];
            o is Some && u.prc_mp.dom().contains(o->Some_0) && u.prc_mp[o->Some_0].owning_ctn == u.cpu_arr[c as int].owning_ctn
        }
}

/// An entry shown under a non-default PCID `pcid` of a valid cpu `c` that overlaps the BAR page `q` names a page of a BAR of a
/// function owned by a live process of `c`'s container: RAM frames hold no BAR page; an IO leaf, present or hidden, is cached
/// only while its L3 path resolves or `c` is listed stale for its table, so its function is in the array of the dirty table, whose
/// process owns it and belongs to `c`'s container.
pub proof fn kernel_inv_implies_u_cpu_tlb_bar_entry_owner_in_cpu_container(krnl: &KernelK, c: CpuId, pcid: Pcid, size: PageSize, va: VAddr, q: PAddr)
    requires
        krnl.inv(),
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let e = single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size);
            &&& index_valid(NUM_CPUS, c) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.dom().contains((c, pcid)) && e.dom().contains(va)
            &&& pci_bar_page(u.pci_bars, q) && q < e[va].addr + page_size_byte_count(size) && e[va].addr < q + 0x1000
        }),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let f = pci_bar_function_of_page(u.pci_bars, q)->0;
            let o = u.iommu_root_table.owners[f.0 as int][f.1 as int][f.2 as int];
            o is Some && u.prc_mp.dom().contains(o->Some_0) && u.prc_mp[o->Some_0].owning_ctn == u.cpu_arr[c as int].owning_ctn
        }),
{
    let u = kernel_k_to_kernel_u(*krnl);
    kernel_inv_implies_u_cpu_tlb_entry_names_mapped_page(krnl, c, pcid, size, va);
    kernel_wf_implies_u_ownership_wf(krnl);
    reveal(kernel_u_io_leaf_wf); reveal(kernel_u_cpu_ownership_wf);
    reveal(kernel_k_to_kernel_u);
    reveal(CpuTLB::inv);
    kernel_cpu_tlb_projection_at(krnl, (c, pcid));
    let tlb = krnl.cpu_tlb.spec_index((c, pcid));
    let dirty = krnl.cpu_arr.spec_index(c).view().view().tlb_dirty_map().spec_index(pcid)->Some_0;
    let pt = dirty.pt_ptr;
    let whole = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt);
    let bars = krnl.pci_bars.view();
    let frame = single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size)[va].addr;
    let (l4i, l3i, l2i, l1i) = (spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
    reveal(cpu_tlb_wf);
    cpu_tlb_wf_at(krnl.cpu_tlb, krnl.pt_mp, krnl.pt_lower.view(), krnl.cpu_arr, krnl.pcid_needflush, c, pcid);
    pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pt);
    bar_page_implies_aligned(bars, q);
    page_ptr_roundtrip(); page_ptr_valid_implies_page_index_valid();
    let stale_or_resolved = whole.spec_resolve_mapping_l3(l4i, l3i) is Some || whole.higher.table_stale_cpus.view() != Set::<CpuId>::empty();
    let io = match size {
        PageSize::SZ4k => {
            assert(tlb.tlb_4k().dom().contains(va));
            spec_va_4k_valid_index_roundtrip(va);
            let leaf = whole.spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)->0;
            if leaf.perm.is_io {
                pagetable_pci_mappings_wf_nonempty_4k_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, l4i, l3i, l2i, l1i);
                bar_page_implies_aligned(bars, frame);
                assert(q == frame) by (nonlinear_arith) requires q % 0x1000 == 0, frame % 0x1000 == 0, q < frame + 0x1000, frame < q + 0x1000;
                assert(tlb.tlb_4k().spec_index(va) == tlb.tlb_4k[va]);
                if whole.spec_resolve_mapping_l3(l4i, l3i) is None {
                    assert(whole.spec_resolve_mapping_4k_l1(l4i, l3i, l2i, l1i) is None);
                    assert(whole.higher.table_stale_cpus.view().contains(c));
                    if whole.higher.table_stale_cpus.view() == Set::<CpuId>::empty() { assert(!Set::<CpuId>::empty().contains(c)); }
                }
                pagetable_pci_mappings_wf_nonempty_4k_function_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, l4i, l3i, l2i, l1i);
            } else {
                mapped_4k_page_pagetable_wf_nonempty_leaf_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, l4i, l3i, l2i, l1i);
                let pg = page_ptr2page_index(leaf.addr);
                mapped_4k_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pg, pt, va);
                page_not_unavailable_implies_not_bar_page(krnl, pg);
                assert(frame % 0x1000 == 0) by (nonlinear_arith) requires frame == pg as int * 4096;
                assert(q == frame) by (nonlinear_arith) requires q % 0x1000 == 0, frame % 0x1000 == 0, q < frame + 0x1000, frame < q + 0x1000;
            }
            leaf.perm.is_io
        },
        PageSize::SZ2m => {
            assert(tlb.tlb_2m().dom().contains(va));
            spec_va_2m_valid_index_roundtrip(va);
            let leaf = whole.spec_nonempty_2m_l2(l4i, l3i, l2i)->0;
            if leaf.perm.is_io {
                pagetable_pci_mappings_wf_nonempty_2m_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, l4i, l3i, l2i);
                assert(tlb.tlb_2m().spec_index(va) == tlb.tlb_2m[va]);
                assert(PAGE_SZ_2M == 0x200000) by (compute);
                assert(frame <= q < frame + 0x200000) by (nonlinear_arith) requires q % 0x1000 == 0, frame % 0x200000 == 0, q < frame + 0x200000, frame < q + 0x1000;
                bar_chunk_page_implies_function_of_chunk(bars, frame, q);
                if whole.spec_resolve_mapping_l3(l4i, l3i) is None {
                    assert(whole.spec_resolve_mapping_2m_l2(l4i, l3i, l2i) is None);
                    assert(whole.higher.table_stale_cpus.view().contains(c));
                    if whole.higher.table_stale_cpus.view() == Set::<CpuId>::empty() { assert(!Set::<CpuId>::empty().contains(c)); }
                }
                pagetable_pci_mappings_wf_nonempty_2m_function_at(bars, krnl.pt_mp, krnl.pt_lower.view(), pt, l4i, l3i, l2i);
            } else {
                mapped_2m_page_pagetable_wf_nonempty_leaf_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, l4i, l3i, l2i);
                let head = page_ptr2page_index(leaf.addr);
                mapped_2m_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, head, pt, va);
                hugepage_2m_wf_head_at(krnl.pg_arr, head);
                assert(frame == head as int * 4096);
                assert(frame <= q < frame + 0x200000) by (nonlinear_arith) requires q % 0x1000 == 0, head % 512 == 0, frame == head as int * 4096, q < frame + 0x200000, frame < q + 0x1000;
                mapped_huge_page_implies_no_bar_page(krnl, head, 512, q);
            }
            leaf.perm.is_io
        },
        PageSize::SZ1g => {
            assert(tlb.tlb_1g().dom().contains(va));
            spec_va_1g_valid_index_roundtrip(va);
            let leaf = whole.spec_nonempty_1g_l3(l4i, l3i)->0;
            mapped_1g_page_pagetable_wf_nonempty_leaf_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, l4i, l3i);
            let head = page_ptr2page_index(leaf.addr);
            mapped_1g_page_pagetable_wf_page_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, head, pt, va);
            hugepage_1g_wf_head_at(krnl.pg_arr, head);
            assert(frame == head as int * 4096);
            assert(frame <= q < frame + 0x40000000) by (nonlinear_arith) requires q % 0x1000 == 0, head % 262144 == 0, frame == head as int * 4096, q < frame + 0x40000000, frame < q + 0x1000;
            mapped_huge_page_implies_no_bar_page(krnl, head, 262144, q);
            false
        },
    };
    let f = pci_bar_function_of_page(bars, q)->0;
    assert(whole.higher.pci.view().dom().contains(f));
    pci_function_ownership_wf_pagetable_at(krnl.irt.view(), krnl.prc_mp, krnl.pt_mp, pt, f);
    reveal(cpu_dirty_map_process_pcid_match); reveal(cpu_dirty_map_process_in_cpu_container);
    let cpu_ctn = krnl.cpu_arr.spec_index(c).view().view().view().owning_ctn;
    assert(krnl.prc_mp.dom().contains(dirty.prc_ptr) && krnl.prc_mp.spec_index(dirty.prc_ptr).view().pt_ptr == pt);
    assert(krnl.ctn_mp.spec_index(cpu_ctn).view_ghost().owned_prcs.view().contains(dirty.prc_ptr));
    process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, dirty.prc_ptr);
    assert(u.ctn_mp.dom().contains(u.cpu_arr[c as int].owning_ctn));
    container_process_wf_container_at(krnl.ctn_mp, krnl.prc_mp, cpu_ctn, dirty.prc_ptr);
    reveal(IommuRootTable::to_u);
}

/// The user projection of a well-formed kernel satisfies `kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf`.
pub proof fn kernel_inv_implies_u_cpu_tlb_bar_owner_in_cpu_container_wf(krnl: &KernelK)
    requires krnl.inv(),
    ensures kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf(kernel_k_to_kernel_u(*krnl)),
{
    let u = kernel_k_to_kernel_u(*krnl);
    reveal(kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf);
    assert forall|c: CpuId, pcid: Pcid, size: PageSize, va: VAddr, q: PAddr| #![trigger single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size)[va], pci_bar_page(u.pci_bars, q)]
        index_valid(NUM_CPUS, c) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.dom().contains((c, pcid)) && single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size).dom().contains(va)
            && pci_bar_page(u.pci_bars, q) && q < single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size)[va].addr + page_size_byte_count(size)
            && single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], size)[va].addr < q + 0x1000 implies {
            let f = pci_bar_function_of_page(u.pci_bars, q)->0;
            let o = u.iommu_root_table.owners[f.0 as int][f.1 as int][f.2 as int];
            o is Some && u.prc_mp.dom().contains(o->Some_0) && u.prc_mp[o->Some_0].owning_ctn == u.cpu_arr[c as int].owning_ctn
        } by { kernel_inv_implies_u_cpu_tlb_bar_entry_owner_in_cpu_container(krnl, c, pcid, size, va, q); };
}
}
