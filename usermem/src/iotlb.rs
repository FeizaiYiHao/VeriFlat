//! The IOTLB invariant `iotlb_translations_outside`: no 4K IOTLB translation of a domain of `x`, present or awaiting its
//! flush, names a byte `y` maps. It is assumed for the first state of a trace and kept by every step
//! (`step_facts_implies_iotlb_translations_outside`), from per-step facts proved per label (`iotlb_steps`).
use vstd::prelude::*;
use crate::*;
use crate::ni::*;
use crate::cpu_tlb::*;
use veriflat_noninterference::*;

verus! {
/// The process owning the anchor B/D/F of `did`, if any.
pub open spec fn did_owner(u: KernelU, did: VtdDomainId) -> Option<RwLockProcessPtr> {
    let anchor = pci_bdf_of_did(did);
    u.iommu_root_table.owners[anchor.0 as int][anchor.1 as int][anchor.2 as int]
}

/// The IOTLB caches a 4K translation of `did` at `iova` whose frame contains the byte `a`.
pub open spec fn iotlb_entry_covers(u: KernelU, did: VtdDomainId, iova: VAddr, a: PAddr) -> bool {
    &&& u.iommu_tlb.dom().contains(did) && u.iommu_tlb[did].tlb_4k.dom().contains(iova)
    &&& u.iommu_tlb[did].tlb_4k[iova].addr <= a < u.iommu_tlb[did].tlb_4k[iova].addr + 0x1000
}

/// No 4K IOTLB translation of a domain of `x`, present in its table or awaiting its flush, names a byte `y` maps.
pub open spec fn iotlb_translations_outside(u: KernelU, x: RwLockContainerPtr, y: RwLockContainerPtr) -> bool {
    forall|did: VtdDomainId, iova: VAddr, a: PAddr| #![trigger iotlb_entry_covers(u, did, iova, a), domain_maps_byte(u, y, a)]
        did_in_domain(u, did, x) && iotlb_entry_covers(u, did, iova, a) ==> !domain_maps_byte(u, y, a)
}

/// No 4K IOTLB translation names the byte `a`.
pub open spec fn iotlb_free_byte(u: KernelU, a: PAddr) -> bool {
    forall|did: VtdDomainId, iova: VAddr| #![trigger iotlb_entry_covers(u, did, iova, a)] !iotlb_entry_covers(u, did, iova, a)
}

/// The process whose page the 4K share of the thread on cpu `d` copies.
pub open spec fn share_4k_source_process(u: KernelU, d: CpuId) -> RwLockProcessPtr { u.thrd_mp[share_4k_objects(u, d).source_thrd].owning_prc }

/// The frame the next 4K share leaf of the thread on cpu `d` copies.
pub open spec fn share_4k_shared_frame(u: KernelU, d: CpuId) -> PAddr {
    let progress = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].syscall_progress->Some_0;
    u.prc_mp[share_4k_source_process(u, d)].pt->Some_0.mapping_4k[progress->Share4k_source_range.view()[progress->Share4k_shared as int]].addr
}

/// The step `l` of cpu `d` is a 4K share leaf from a process outside the domain rooted at `root`, whose shared frame contains `a`.
pub open spec fn share_4k_copied_byte_from_outside(u: KernelU, l: StepLabel, d: CpuId, root: RwLockContainerPtr, a: PAddr) -> bool {
    &&& l is Share4kLeaf && !in_domain(u, root, u.prc_mp[share_4k_source_process(u, d)].owning_ctn)
    &&& share_4k_shared_frame(u, d) <= a < share_4k_shared_frame(u, d) + 0x1000
}

/// The IOTLB entry of `did` at `iova` in `u` is the present 4K leaf at `iova` of the IOMMU table of the anchor owner of `did`.
pub open spec fn iotlb_entry_present_in_owner_table(u: KernelU, did: VtdDomainId, iova: VAddr) -> bool {
    let q = did_owner(u, did)->Some_0;
    &&& did_owner(u, did) is Some && u.prc_mp.dom().contains(q) && u.prc_mp[q].it is Some
    &&& u.prc_mp[q].it->Some_0.mapping_4k.dom().contains(iova) && u.prc_mp[q].it->Some_0.mapping_4k[iova].addr == u.iommu_tlb[did].tlb_4k[iova].addr
}

/// Every 4K IOTLB entry after the step either was the same entry before, under a DID whose anchor owner is unchanged or
/// gone, or is the present 4K leaf of the IOMMU table of the anchor owner after the step.
pub open spec fn iotlb_entries_kept_or_present(old: KernelU, new: KernelU) -> bool {
    forall|did: VtdDomainId, iova: VAddr| #![trigger new.iommu_tlb[did].tlb_4k.dom().contains(iova)]
        new.iommu_tlb.dom().contains(did) && new.iommu_tlb[did].tlb_4k.dom().contains(iova) ==> {
            ||| old.iommu_tlb.dom().contains(did) && old.iommu_tlb[did].tlb_4k.dom().contains(iova) && old.iommu_tlb[did].tlb_4k[iova].addr == new.iommu_tlb[did].tlb_4k[iova].addr
                && (did_owner(new, did) == did_owner(old, did) || did_owner(new, did) is None)
            ||| iotlb_entry_present_in_owner_table(new, did, iova)
        }
}

/// The process record `n` keeps the container of `o` and maps a subset of what `o` maps.
pub open spec fn process_mappings_not_grown(n: ProcessU, o: ProcessU) -> bool {
    &&& n.owning_ctn == o.owning_ctn
    &&& n.pt is Some ==> o.pt is Some && n.pt->Some_0.mapping_4k.submap_of(o.pt->Some_0.mapping_4k) && n.pt->Some_0.mapping_2m.submap_of(o.pt->Some_0.mapping_2m)
        && n.pt->Some_0.mapping_1g.submap_of(o.pt->Some_0.mapping_1g)
    &&& n.it is Some ==> o.it is Some && n.it->Some_0.mapping_4k.submap_of(o.it->Some_0.mapping_4k)
}

/// The process record `n` maps nothing.
pub open spec fn process_mappings_empty(n: ProcessU) -> bool {
    &&& n.pt is Some ==> n.pt->Some_0.mapping_4k.dom().is_empty() && n.pt->Some_0.mapping_2m.dom().is_empty() && n.pt->Some_0.mapping_1g.dom().is_empty()
    &&& n.it is Some ==> n.it->Some_0.mapping_4k.dom().is_empty()
}

/// The step keeps or drops every IOTLB entry or replaces it by a present leaf, every process alive before keeps its container
/// and maps no more than before, every new process maps nothing, and no container alive before joins the subtree of a
/// container alive before.
pub open spec fn mem_layout_not_grown(old: KernelU, new: KernelU) -> bool {
    &&& iotlb_entries_kept_or_present(old, new)
    &&& forall|p: RwLockProcessPtr| #![trigger new.prc_mp[p]] new.prc_mp.dom().contains(p) ==>
        if old.prc_mp.dom().contains(p) { process_mappings_not_grown(new.prc_mp[p], old.prc_mp[p]) } else { process_mappings_empty(new.prc_mp[p]) }
    &&& forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger new.ctn_mp[c].subtree_set.contains(e)]
        new.ctn_mp.dom().contains(c) && old.ctn_mp.dom().contains(c) && old.ctn_mp.dom().contains(e) && new.ctn_mp[c].subtree_set.contains(e) ==> old.ctn_mp[c].subtree_set.contains(e)
}

/// The process records `a` and `b` agree on the container and on every mapping.
pub open spec fn process_mappings_eq(a: ProcessU, b: ProcessU) -> bool {
    &&& a.owning_ctn == b.owning_ctn
    &&& (a.pt is Some) == (b.pt is Some) && a.pt->Some_0.mapping_4k == b.pt->Some_0.mapping_4k && a.pt->Some_0.mapping_2m == b.pt->Some_0.mapping_2m
        && a.pt->Some_0.mapping_1g == b.pt->Some_0.mapping_1g
    &&& (a.it is Some) == (b.it is Some) && a.it->Some_0.mapping_4k == b.it->Some_0.mapping_4k
}

/// The step keeps the IOTLB, the PCI function owners, every process's container and mappings, and every container's subtree
/// and processes.
pub open spec fn mem_layout_kept(old: KernelU, new: KernelU) -> bool {
    &&& new.iommu_tlb == old.iommu_tlb && new.iommu_root_table.owners == old.iommu_root_table.owners
    &&& forall|p: RwLockProcessPtr| #![trigger new.prc_mp[p]] old.prc_mp.dom().contains(p) ==> new.prc_mp.dom().contains(p) && process_mappings_eq(new.prc_mp[p], old.prc_mp[p])
    &&& new.ctn_mp.dom() == old.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger new.ctn_mp[c]] old.ctn_mp.dom().contains(c)
        ==> new.ctn_mp[c].subtree_set == old.ctn_mp[c].subtree_set && new.ctn_mp[c].owned_prcs == old.ctn_mp[c].owned_prcs
}

/// Every process alive before and after the step keeps its container.
pub open spec fn process_owners_kept(old: KernelU, new: KernelU) -> bool {
    forall|p: RwLockProcessPtr| #![trigger new.prc_mp[p]] old.prc_mp.dom().contains(p) && new.prc_mp.dom().contains(p) ==> new.prc_mp[p].owning_ctn == old.prc_mp[p].owning_ctn
}

/// A container alive before the step that lies in the domain rooted at `root` after it lay in it before.
pub open spec fn domain_containers_not_gained(old: KernelU, new: KernelU, root: RwLockContainerPtr) -> bool {
    forall|c: RwLockContainerPtr| #![trigger in_domain(new, root, c)] old.ctn_mp.dom().contains(c) && in_domain(new, root, c) ==> in_domain(old, root, c)
}

/// A byte the domain rooted at `root` maps after the step and did not map before is named, before it, by no IOTLB translation
/// and no translation a cpu outside the domain shows under a non-default PCID, or lies in the frame a 4K share leaf copies from a
/// process outside the domain.
pub open spec fn domain_bytes_gained_fresh(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, root: RwLockContainerPtr) -> bool {
    forall|a: PAddr| #![trigger domain_maps_byte(new, root, a)] domain_maps_byte(new, root, a) && !domain_maps_byte(old, root, a)
        ==> translation_free_byte(old, root, a) || share_4k_copied_byte_from_outside(old, l, d, root, a)
}

/// What a step needs to keep the IOTLB invariant, for the domain rooted at `s` that takes it.
pub open spec fn iotlb_step_facts(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr) -> bool {
    &&& iotlb_entries_kept_or_present(old, new)
    &&& process_owners_kept(old, new)
    &&& new.ctn_mp.dom().contains(s) ==> domain_containers_not_gained(old, new, s)
    &&& new.ctn_mp.dom().contains(s) ==> domain_bytes_gained_fresh(old, new, l, d, s)
}

/// Every entry of the memory view of `root` after the step is an entry of it before.
pub open spec fn memory_view_included(old: KernelU, new: KernelU, root: RwLockContainerPtr) -> bool {
    let (vn, vo) = (memory_view(new, root), memory_view(old, root));
    &&& forall|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_4k[k]] vn.pt_4k.dom().contains(k) ==> vo.pt_4k.dom().contains(k) && vo.pt_4k[k] == vn.pt_4k[k]
    &&& forall|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_2m[k]] vn.pt_2m.dom().contains(k) ==> vo.pt_2m.dom().contains(k) && vo.pt_2m[k] == vn.pt_2m[k]
    &&& forall|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_1g[k]] vn.pt_1g.dom().contains(k) ==> vo.pt_1g.dom().contains(k) && vo.pt_1g[k] == vn.pt_1g[k]
    &&& forall|k: (RwLockProcessPtr, VAddr)| #![trigger vn.iommu_4k[k]] vn.iommu_4k.dom().contains(k) ==> vo.iommu_4k.dom().contains(k) && vo.iommu_4k[k] == vn.iommu_4k[k]
}

/// A byte mapped through an included view was mapped before.
pub proof fn memory_view_included_implies_byte_kept(old: KernelU, new: KernelU, root: RwLockContainerPtr, a: PAddr)
    requires memory_view_included(old, new, root), domain_maps_byte(new, root, a),
    ensures domain_maps_byte(old, root, a),
{
    let (vn, vo) = (memory_view(new, root), memory_view(old, root));
    if exists|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_4k[k]] vn.pt_4k.dom().contains(k) && vn.pt_4k[k] <= a < vn.pt_4k[k] + 0x1000 {
        let k = choose|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_4k[k]] vn.pt_4k.dom().contains(k) && vn.pt_4k[k] <= a < vn.pt_4k[k] + 0x1000;
        assert(vo.pt_4k[k] == vn.pt_4k[k]);
    } else if exists|k: (RwLockProcessPtr, VAddr)| #![trigger vn.iommu_4k[k]] vn.iommu_4k.dom().contains(k) && vn.iommu_4k[k] <= a < vn.iommu_4k[k] + 0x1000 {
        let k = choose|k: (RwLockProcessPtr, VAddr)| #![trigger vn.iommu_4k[k]] vn.iommu_4k.dom().contains(k) && vn.iommu_4k[k] <= a < vn.iommu_4k[k] + 0x1000;
        assert(vo.iommu_4k[k] == vn.iommu_4k[k]);
    } else if exists|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_2m[k]] vn.pt_2m.dom().contains(k) && vn.pt_2m[k] <= a < vn.pt_2m[k] + 0x200000 {
        let k = choose|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_2m[k]] vn.pt_2m.dom().contains(k) && vn.pt_2m[k] <= a < vn.pt_2m[k] + 0x200000;
        assert(vo.pt_2m[k] == vn.pt_2m[k]);
    } else {
        let k = choose|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_1g[k]] vn.pt_1g.dom().contains(k) && vn.pt_1g[k] <= a < vn.pt_1g[k] + 0x40000000;
        assert(vo.pt_1g[k] == vn.pt_1g[k]);
    }
}

/// A step that grows no layout keeps the memory view of `root` included in the old one, given the containers of the old
/// processes.
pub proof fn mem_layout_not_grown_implies_memory_view_included(old: KernelU, new: KernelU, root: RwLockContainerPtr)
    requires
        mem_layout_not_grown(old, new), kernel_u_ownership_wf(old), old.ctn_mp.dom().contains(root), new.ctn_mp.dom().contains(root),
    ensures memory_view_included(old, new, root), domain_containers_not_gained(old, new, root),
{
    reveal(kernel_u_process_ownership_wf);
    assert forall|c: RwLockContainerPtr| #![trigger in_domain(new, root, c)] old.ctn_mp.dom().contains(c) && in_domain(new, root, c) implies in_domain(old, root, c) by {
        if c != root { assert(new.ctn_mp[root].subtree_set.contains(c)); }
    };
    assert forall|p: RwLockProcessPtr| #![trigger new.prc_mp[p]] new.prc_mp.dom().contains(p) && in_domain(new, root, new.prc_mp[p].owning_ctn) && old.prc_mp.dom().contains(p)
        implies in_domain(old, root, old.prc_mp[p].owning_ctn) by {
        assert(old.prc_mp.dom().contains(p));
        assert(new.prc_mp[p].owning_ctn == old.prc_mp[p].owning_ctn);
        assert(in_domain(new, root, old.prc_mp[p].owning_ctn));
    };
}

/// A step that grows no layout gives the step facts for the domain rooted at `s`.
pub proof fn mem_layout_not_grown_implies_iotlb_step_facts(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires mem_layout_not_grown(old, new), kernel_u_ownership_wf(old), old.ctn_mp.dom().contains(s),
    ensures iotlb_step_facts(old, new, l, d, s),
{
    assert forall|p: RwLockProcessPtr| #![trigger new.prc_mp[p]] old.prc_mp.dom().contains(p) && new.prc_mp.dom().contains(p) implies new.prc_mp[p].owning_ctn == old.prc_mp[p].owning_ctn by {};
    if new.ctn_mp.dom().contains(s) {
        mem_layout_not_grown_implies_memory_view_included(old, new, s);
        assert forall|a: PAddr| #![trigger domain_maps_byte(new, s, a)] domain_maps_byte(new, s, a) && !domain_maps_byte(old, s, a)
            implies translation_free_byte(old, s, a) || share_4k_copied_byte_from_outside(old, l, d, s, a) by { memory_view_included_implies_byte_kept(old, new, s, a); };
    }
}

/// A step that keeps the layout grows none: a process alive after it is listed by its container, whose list the step keeps,
/// so it was alive before.
pub proof fn mem_layout_kept_implies_iotlb_step_facts(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires mem_layout_kept(old, new), kernel_u_ownership_wf(old), kernel_u_ownership_wf(new), old.ctn_mp.dom().contains(s),
    ensures iotlb_step_facts(old, new, l, d, s),
{
    reveal(kernel_u_process_ownership_wf);
    assert forall|p: RwLockProcessPtr| #![trigger new.prc_mp[p]] new.prc_mp.dom().contains(p) implies
        if old.prc_mp.dom().contains(p) { process_mappings_not_grown(new.prc_mp[p], old.prc_mp[p]) } else { process_mappings_empty(new.prc_mp[p]) } by {
        let c = new.prc_mp[p].owning_ctn;
        assert(new.prc_mp.dom().contains(p));
        assert(new.ctn_mp.dom().contains(c) && new.ctn_mp[c].owned_prcs.contains(p));
        assert(old.ctn_mp[c].owned_prcs.contains(p));
        assert(old.prc_mp.dom().contains(p));
        assert(process_mappings_eq(new.prc_mp[p], old.prc_mp[p]));
    };
    assert forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger new.ctn_mp[c].subtree_set.contains(e)]
        new.ctn_mp.dom().contains(c) && old.ctn_mp.dom().contains(c) && old.ctn_mp.dom().contains(e) && new.ctn_mp[c].subtree_set.contains(e) implies old.ctn_mp[c].subtree_set.contains(e) by {
        assert(new.ctn_mp[c].subtree_set == old.ctn_mp[c].subtree_set);
    };
    assert forall|did: VtdDomainId, iova: VAddr| #![trigger new.iommu_tlb[did].tlb_4k.dom().contains(iova)]
        new.iommu_tlb.dom().contains(did) && new.iommu_tlb[did].tlb_4k.dom().contains(iova) implies {
            ||| old.iommu_tlb.dom().contains(did) && old.iommu_tlb[did].tlb_4k.dom().contains(iova) && old.iommu_tlb[did].tlb_4k[iova].addr == new.iommu_tlb[did].tlb_4k[iova].addr
                && (did_owner(new, did) == did_owner(old, did) || did_owner(new, did) is None)
            ||| iotlb_entry_present_in_owner_table(new, did, iova)
        } by {};
    mem_layout_not_grown_implies_iotlb_step_facts(old, new, l, d, s);
}

/// A byte of the frame of an IOMMU-table leaf of a process of `root` is a byte `root` maps.
pub proof fn iommu_mapping_byte_implies_domain_maps_byte(u: KernelU, root: RwLockContainerPtr, q: RwLockProcessPtr, iova: VAddr, a: PAddr)
    requires
        u.prc_mp.dom().contains(q), in_domain(u, root, u.prc_mp[q].owning_ctn), u.prc_mp[q].it is Some, u.prc_mp[q].it->Some_0.mapping_4k.dom().contains(iova),
        u.prc_mp[q].it->Some_0.mapping_4k[iova].addr <= a < u.prc_mp[q].it->Some_0.mapping_4k[iova].addr + 0x1000,
    ensures domain_maps_byte(u, root, a),
{ assert(memory_view(u, root).iommu_4k[(q, iova)] == u.prc_mp[q].it->Some_0.mapping_4k[iova].addr); }

/// A step with the step facts for the domain `s` that takes it keeps the IOTLB invariant from `x` toward `y`, when `x` and `y`
/// are isolated after it, a domain that does not take it keeps its view, and a 4K share from outside `y` into `y` copies a
/// frame no IOTLB translation of a domain of `x` names.
pub proof fn step_facts_implies_iotlb_translations_outside(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr, x: RwLockContainerPtr,
    y: RwLockContainerPtr)
    requires
        iotlb_step_facts(old, new, l, d, s), kernel_u_ownership_wf(old), kernel_u_ownership_wf(new), kernel_u_iotlb_matches_present_wf(old),
        isolated(old, x, y), isolated(new, x, y), iotlb_translations_outside(old, x, y),
        s != x ==> domain_view(new, x) =~~= domain_view(old, x),
        s != y ==> domain_view(new, y) =~~= domain_view(old, y),
        s == y && l is Share4kLeaf ==> share_4k_frame_outside_iotlb(old, d, y, x),
    ensures iotlb_translations_outside(new, x, y),
{
    assert forall|did: VtdDomainId, iova: VAddr, a: PAddr| #![trigger iotlb_entry_covers(new, did, iova, a), domain_maps_byte(new, y, a)]
        did_in_domain(new, did, x) && iotlb_entry_covers(new, did, iova, a) implies !domain_maps_byte(new, y, a) by {
        let q = did_owner(new, did)->Some_0;
        if iotlb_entry_present_in_owner_table(new, did, iova) {
            iommu_mapping_byte_implies_domain_maps_byte(new, x, q, iova, a);
            kernel_u_io_leaf_wf_implies_leaf_addr_aligned_wf(new);
            memory_iso_implies_no_shared_byte(new, x, y, a);
        } else {
            assert(new.iommu_tlb[did].tlb_4k.dom().contains(iova));
            assert(old.iommu_tlb.dom().contains(did) && old.iommu_tlb[did].tlb_4k.dom().contains(iova) && did_owner(new, did) == did_owner(old, did));
            reveal(kernel_u_iotlb_matches_present_wf);
            assert(old.iommu_tlb[did].tlb_4k.dom().contains(iova));
            assert(old.prc_mp.dom().contains(q));
            assert(new.prc_mp[q].owning_ctn == old.prc_mp[q].owning_ctn);
            if s == x {
                reveal(kernel_u_process_ownership_wf);
                assert(old.ctn_mp.dom().contains(old.prc_mp[q].owning_ctn));
                assert(in_domain(new, x, old.prc_mp[q].owning_ctn));
            } else {
                assert(domain_view(new, x).processes.dom().contains(q));
                assert(domain_view(old, x).processes.dom().contains(q));
            }
            assert(did_in_domain(old, did, x));
            assert(iotlb_entry_covers(old, did, iova, a));
            assert(!domain_maps_byte(old, y, a));
            if domain_maps_byte(new, y, a) {
                if s == y {
                    if !domain_maps_byte(old, y, a) {
                        if share_4k_copied_byte_from_outside(old, l, d, y, a) {
                            let f = share_4k_shared_frame(old, d);
                            assert(old.iommu_tlb[did].tlb_4k[iova].addr < f + 0x1000 && f < old.iommu_tlb[did].tlb_4k[iova].addr + 0x1000);
                        } else { assert(!iotlb_entry_covers(old, did, iova, a)); }
                    }
                } else {
                    domain_view_eq_implies_memory_view_eq(old, new, y);
                    assert(memory_view(new, y) == memory_view(old, y));
                    assert(domain_maps_byte(old, y, a));
                }
            }
        }
    };
}

/// The frame the 4K share leaf of the thread on cpu `d` copies from outside the domain rooted at `y` overlaps no 4K IOTLB
/// translation of a domain of `x`.
pub open spec fn share_4k_frame_outside_iotlb(u: KernelU, d: CpuId, y: RwLockContainerPtr, x: RwLockContainerPtr) -> bool {
    let f = share_4k_shared_frame(u, d);
    !in_domain(u, y, u.prc_mp[share_4k_source_process(u, d)].owning_ctn) ==> forall|did: VtdDomainId, iova: VAddr| #![trigger u.iommu_tlb[did].tlb_4k[iova]]
        u.iommu_tlb.dom().contains(did) && did_in_domain(u, did, x) && u.iommu_tlb[did].tlb_4k.dom().contains(iova)
            ==> !(u.iommu_tlb[did].tlb_4k[iova].addr < f + 0x1000 && f < u.iommu_tlb[did].tlb_4k[iova].addr + 0x1000)
}
/// Every mapping of `n` was the same mapping of `o`, except the one at `va` when `skip` holds.
pub open spec fn mappings_included_except(n: Map<VAddr, MapEntry>, o: Map<VAddr, MapEntry>, skip: bool, va: VAddr) -> bool {
    forall|v: VAddr| #![trigger n[v]] n.dom().contains(v) && !(skip && v == va) ==> o.dom().contains(v) && o[v] == n[v]
}

/// The process record `n` keeps the container of `o` and maps a subset of what `o` maps, except possibly the 4K page-table
/// (`kind` 0), 4K IOMMU-table (1), 2M (2), or 1G (3) mapping at `va`.
pub open spec fn process_mappings_grown_at(n: ProcessU, o: ProcessU, kind: int, va: VAddr) -> bool {
    &&& n.owning_ctn == o.owning_ctn
    &&& n.pt is Some ==> o.pt is Some && mappings_included_except(n.pt->Some_0.mapping_4k, o.pt->Some_0.mapping_4k, kind == 0, va)
        && mappings_included_except(n.pt->Some_0.mapping_2m, o.pt->Some_0.mapping_2m, kind == 2, va) && mappings_included_except(n.pt->Some_0.mapping_1g, o.pt->Some_0.mapping_1g, kind == 3, va)
    &&& n.it is Some ==> o.it is Some && mappings_included_except(n.it->Some_0.mapping_4k, o.it->Some_0.mapping_4k, kind == 1, va)
}

/// `mem_layout_not_grown`, except that process `p`, alive before, may gain the mapping of kind `kind` at `va`.
pub open spec fn mem_layout_grown_at(old: KernelU, new: KernelU, p: RwLockProcessPtr, kind: int, va: VAddr) -> bool {
    &&& iotlb_entries_kept_or_present(old, new)
    &&& old.prc_mp.dom().contains(p)
    &&& forall|q: RwLockProcessPtr| #![trigger new.prc_mp[q]] new.prc_mp.dom().contains(q) ==>
        if q == p { process_mappings_grown_at(new.prc_mp[q], old.prc_mp[q], kind, va) }
        else if old.prc_mp.dom().contains(q) { process_mappings_not_grown(new.prc_mp[q], old.prc_mp[q]) } else { process_mappings_empty(new.prc_mp[q]) }
    &&& forall|c: RwLockContainerPtr, e: RwLockContainerPtr| #![trigger new.ctn_mp[c].subtree_set.contains(e)]
        new.ctn_mp.dom().contains(c) && old.ctn_mp.dom().contains(c) && old.ctn_mp.dom().contains(e) && new.ctn_mp[c].subtree_set.contains(e) ==> old.ctn_mp[c].subtree_set.contains(e)
}

/// A step that grows the layout only at the mapping of kind `kind` at `va` of process `p` keeps every process's container,
/// gains no container for `root`, and maps no new byte for `root` outside that mapping's frame, which `p`, then in `root`,
/// holds after the step.
pub proof fn mem_layout_grown_at_implies_new_byte_in_mapping(old: KernelU, new: KernelU, p: RwLockProcessPtr, kind: int, va: VAddr, root: RwLockContainerPtr)
    requires mem_layout_grown_at(old, new, p, kind, va), kernel_u_ownership_wf(old), old.ctn_mp.dom().contains(root), new.ctn_mp.dom().contains(root), 0 <= kind < 4,
    ensures
        process_owners_kept(old, new), domain_containers_not_gained(old, new, root),
        forall|a: PAddr| #![trigger domain_maps_byte(new, root, a)] domain_maps_byte(new, root, a) && !domain_maps_byte(old, root, a) ==> {
            let e = view_leaf(memory_view(new, root), kind, (p, va));
            new.prc_mp.dom().contains(p) && in_domain(new, root, new.prc_mp[p].owning_ctn) && e.0 && e.1 <= a < e.1 + e.2
        },
{
    reveal(kernel_u_process_ownership_wf);
    assert forall|q: RwLockProcessPtr| #![trigger new.prc_mp[q]] old.prc_mp.dom().contains(q) && new.prc_mp.dom().contains(q) implies new.prc_mp[q].owning_ctn == old.prc_mp[q].owning_ctn by {};
    assert forall|c: RwLockContainerPtr| #![trigger in_domain(new, root, c)] old.ctn_mp.dom().contains(c) && in_domain(new, root, c) implies in_domain(old, root, c) by {
        if c != root { assert(new.ctn_mp[root].subtree_set.contains(c)); }
    };
    let (vn, vo) = (memory_view(new, root), memory_view(old, root));
    assert forall|a: PAddr| #![trigger domain_maps_byte(new, root, a)] domain_maps_byte(new, root, a) && !domain_maps_byte(old, root, a) implies {
        let e = view_leaf(memory_view(new, root), kind, (p, va));
        new.prc_mp.dom().contains(p) && in_domain(new, root, new.prc_mp[p].owning_ctn) && e.0 && e.1 <= a < e.1 + e.2
    } by {
        if exists|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_4k[k]] vn.pt_4k.dom().contains(k) && vn.pt_4k[k] <= a < vn.pt_4k[k] + 0x1000 {
            let k = choose|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_4k[k]] vn.pt_4k.dom().contains(k) && vn.pt_4k[k] <= a < vn.pt_4k[k] + 0x1000;
            assert(in_domain(new, root, old.prc_mp[k.0].owning_ctn) || !old.prc_mp.dom().contains(k.0));
            if !(kind == 0 && k == (p, va)) { assert(new.prc_mp[k.0].pt->Some_0.mapping_4k[k.1] == new.prc_mp[k.0].pt->Some_0.mapping_4k[k.1]); assert(vo.pt_4k[k] == vn.pt_4k[k]); }
        } else if exists|k: (RwLockProcessPtr, VAddr)| #![trigger vn.iommu_4k[k]] vn.iommu_4k.dom().contains(k) && vn.iommu_4k[k] <= a < vn.iommu_4k[k] + 0x1000 {
            let k = choose|k: (RwLockProcessPtr, VAddr)| #![trigger vn.iommu_4k[k]] vn.iommu_4k.dom().contains(k) && vn.iommu_4k[k] <= a < vn.iommu_4k[k] + 0x1000;
            assert(in_domain(new, root, old.prc_mp[k.0].owning_ctn) || !old.prc_mp.dom().contains(k.0));
            if !(kind == 1 && k == (p, va)) { assert(new.prc_mp[k.0].it->Some_0.mapping_4k[k.1] == new.prc_mp[k.0].it->Some_0.mapping_4k[k.1]); assert(vo.iommu_4k[k] == vn.iommu_4k[k]); }
        } else if exists|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_2m[k]] vn.pt_2m.dom().contains(k) && vn.pt_2m[k] <= a < vn.pt_2m[k] + 0x200000 {
            let k = choose|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_2m[k]] vn.pt_2m.dom().contains(k) && vn.pt_2m[k] <= a < vn.pt_2m[k] + 0x200000;
            assert(in_domain(new, root, old.prc_mp[k.0].owning_ctn) || !old.prc_mp.dom().contains(k.0));
            if !(kind == 2 && k == (p, va)) { assert(new.prc_mp[k.0].pt->Some_0.mapping_2m[k.1] == new.prc_mp[k.0].pt->Some_0.mapping_2m[k.1]); assert(vo.pt_2m[k] == vn.pt_2m[k]); }
        } else {
            let k = choose|k: (RwLockProcessPtr, VAddr)| #![trigger vn.pt_1g[k]] vn.pt_1g.dom().contains(k) && vn.pt_1g[k] <= a < vn.pt_1g[k] + 0x40000000;
            assert(in_domain(new, root, old.prc_mp[k.0].owning_ctn) || !old.prc_mp.dom().contains(k.0));
            if !(kind == 3 && k == (p, va)) { assert(new.prc_mp[k.0].pt->Some_0.mapping_1g[k.1] == new.prc_mp[k.0].pt->Some_0.mapping_1g[k.1]); assert(vo.pt_1g[k] == vn.pt_1g[k]); }
        }
    };
}

/// A step that keeps the IOTLB and the PCI function owners keeps every IOTLB entry under the same owner.
pub proof fn iotlb_and_owners_kept_implies_entries_kept(old: KernelU, new: KernelU)
    requires new.iommu_tlb == old.iommu_tlb, new.iommu_root_table.owners == old.iommu_root_table.owners,
    ensures iotlb_entries_kept_or_present(old, new),
{}

/// A byte of the frame at `frame` of size `size` is named by no 4K IOTLB translation when
/// `kernel_u_no_usable_translation_overlaps_frame` holds for that frame.
pub proof fn no_usable_translation_overlaps_frame_implies_iotlb_free_byte(u: KernelU, size: PageSize, frame: PAddr, a: PAddr)
    requires kernel_u_no_usable_translation_overlaps_frame(u, size, frame), frame <= a < frame + page_size_bytes(size),
    ensures iotlb_free_byte(u, a),
{
    assert forall|did: VtdDomainId, iova: VAddr| #![trigger iotlb_entry_covers(u, did, iova, a)] !iotlb_entry_covers(u, did, iova, a) by {
        if iotlb_entry_covers(u, did, iova, a) { assert(u.iommu_tlb[did].tlb_4k[iova] == u.iommu_tlb[did].tlb_4k[iova]); }
    };
}

/// A step that keeps every IOTLB except that of `did`, which after it holds only what `did` may cache, under unchanged owners
/// for every other DID holding an entry (or none), keeps or replaces by present leaves every IOTLB entry.
pub proof fn iotlb_replaced_by_cacheable_implies_entries_kept_or_present(old: KernelU, new: KernelU, did: VtdDomainId)
    requires
        forall|did2: VtdDomainId| #![trigger new.iommu_tlb.dom().contains(did2)] did2 != did && new.iommu_tlb.dom().contains(did2) ==> old.iommu_tlb.dom().contains(did2) && new.iommu_tlb[did2] == old.iommu_tlb[did2],
        new.iommu_tlb.dom().contains(did) ==> iommu_tlb_subset_of_cacheable_u(new, did, new.iommu_tlb[did]),
        forall|did2: VtdDomainId, iova: VAddr| #![trigger old.iommu_tlb[did2].tlb_4k.dom().contains(iova)]
            did2 != did && old.iommu_tlb.dom().contains(did2) && old.iommu_tlb[did2].tlb_4k.dom().contains(iova) ==> did_owner(new, did2) == did_owner(old, did2) || did_owner(new, did2) is None,
    ensures iotlb_entries_kept_or_present(old, new),
{
    assert forall|did2: VtdDomainId, iova: VAddr| #![trigger new.iommu_tlb[did2].tlb_4k.dom().contains(iova)]
        new.iommu_tlb.dom().contains(did2) && new.iommu_tlb[did2].tlb_4k.dom().contains(iova) implies {
            ||| old.iommu_tlb.dom().contains(did2) && old.iommu_tlb[did2].tlb_4k.dom().contains(iova) && old.iommu_tlb[did2].tlb_4k[iova].addr == new.iommu_tlb[did2].tlb_4k[iova].addr
                && (did_owner(new, did2) == did_owner(old, did2) || did_owner(new, did2) is None)
            ||| iotlb_entry_present_in_owner_table(new, did2, iova)
        } by {
        if did2 == did {
            assert(new.iommu_tlb[did].tlb_4k().dom().contains(iova));
            assert(new.iommu_tlb[did].tlb_4k() == new.iommu_tlb[did].tlb_4k);
        } else { assert(old.iommu_tlb[did2].tlb_4k.dom().contains(iova)); }
    };
}

} // verus!
