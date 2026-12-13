use vstd::prelude::*;
use crate::*;

verus! {
/// The container subtrees rooted at `a` and `b` share no container.
pub open spec fn domains_disjoint(u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr) -> bool {
    &&& u.ctn_mp.dom().contains(a)
    &&& u.ctn_mp.dom().contains(b)
    &&& !in_domain(u, a, b)
    &&& !in_domain(u, b, a)
    &&& forall|c: RwLockContainerPtr| #![trigger u.ctn_mp[a].subtree_set.contains(c)] #![trigger u.ctn_mp[b].subtree_set.contains(c)]
        !(u.ctn_mp[a].subtree_set.contains(c) && u.ctn_mp[b].subtree_set.contains(c))
}

/// Processes of the domain have no 2M or 1G IOMMU-table entries; no syscall creates them, so `memory_iso` over 4K IOMMU-table entries covers all memory the domain reaches by DMA.
pub open spec fn domain_no_iommu_huge(u: KernelU, root: RwLockContainerPtr) -> bool {
    forall|p: RwLockProcessPtr| #![trigger u.prc_mp[p]] u.prc_mp.dom().contains(p) && in_domain(u, root, u.prc_mp[p].owning_ctn) ==> {
        &&& u.prc_mp[p].it is Some ==> u.prc_mp[p].it->Some_0.mapping_2m.dom().is_empty()
        &&& u.prc_mp[p].it is Some ==> u.prc_mp[p].it->Some_0.mapping_1g.dom().is_empty()
    }
}

/// The 2M frame starting at `base` contains the address `addr`.
#[verifier::opaque]
pub open spec fn in_2m_frame(base: usize, addr: usize) -> bool { base <= addr < base + 0x200000 }

/// The 1G frame starting at `base` contains the address `addr`.
#[verifier::opaque]
pub open spec fn in_1g_frame(base: usize, addr: usize) -> bool { base <= addr < base + 0x4000_0000 }

/// The physical frames the processes of the domain rooted at `root` map, keyed by process and virtual address: the addresses of their 4K, 2M, and 1G page-table entries and 4K IOMMU-table entries; it reads only `process_map` and the subtree of `root`.
#[verifier::ext_equal]
pub ghost struct MemoryView {
    pub pt_4k: IMap<(RwLockProcessPtr, VAddr), usize>,
    pub pt_2m: IMap<(RwLockProcessPtr, VAddr), usize>,
    pub pt_1g: IMap<(RwLockProcessPtr, VAddr), usize>,
    pub iommu_4k: IMap<(RwLockProcessPtr, VAddr), usize>,
}

pub open spec fn memory_view(u: KernelU, root: RwLockContainerPtr) -> MemoryView {
    let procs = u.prc_mp;
    let subtree = u.ctn_mp[root].subtree_set;
    MemoryView {
        pt_4k: IMap::new(|k: (RwLockProcessPtr, VAddr)| procs.dom().contains(k.0) && (procs[k.0].owning_ctn == root || subtree.contains(procs[k.0].owning_ctn))
            && procs[k.0].pt is Some && procs[k.0].pt->Some_0.mapping_4k.dom().contains(k.1), |k: (RwLockProcessPtr, VAddr)| procs[k.0].pt->Some_0.mapping_4k[k.1].addr),
        pt_2m: IMap::new(|k: (RwLockProcessPtr, VAddr)| procs.dom().contains(k.0) && (procs[k.0].owning_ctn == root || subtree.contains(procs[k.0].owning_ctn))
            && procs[k.0].pt is Some && procs[k.0].pt->Some_0.mapping_2m.dom().contains(k.1), |k: (RwLockProcessPtr, VAddr)| procs[k.0].pt->Some_0.mapping_2m[k.1].addr),
        pt_1g: IMap::new(|k: (RwLockProcessPtr, VAddr)| procs.dom().contains(k.0) && (procs[k.0].owning_ctn == root || subtree.contains(procs[k.0].owning_ctn))
            && procs[k.0].pt is Some && procs[k.0].pt->Some_0.mapping_1g.dom().contains(k.1), |k: (RwLockProcessPtr, VAddr)| procs[k.0].pt->Some_0.mapping_1g[k.1].addr),
        iommu_4k: IMap::new(|k: (RwLockProcessPtr, VAddr)| procs.dom().contains(k.0) && (procs[k.0].owning_ctn == root || subtree.contains(procs[k.0].owning_ctn))
            && procs[k.0].it is Some && procs[k.0].it->Some_0.mapping_4k.dom().contains(k.1), |k: (RwLockProcessPtr, VAddr)| procs[k.0].it->Some_0.mapping_4k[k.1].addr),
    }
}

/// No physical page is mapped, through a 4K, 2M, or 1G page-table entry or a 4K IOMMU-table entry, both by a process of `a` and by a process of `b`; a 2M or 1G entry maps the frame starting at its address (`in_2m_frame`, `in_1g_frame`).
pub open spec fn memory_iso(u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr) -> bool {
    let va = memory_view(u, a);
    let vb = memory_view(u, b);
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_4k[x], vb.pt_4k[y]]
        va.pt_4k.dom().contains(x) && vb.pt_4k.dom().contains(y) ==> va.pt_4k[x] != vb.pt_4k[y]
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_4k[x], vb.iommu_4k[y]]
        va.pt_4k.dom().contains(x) && vb.iommu_4k.dom().contains(y) ==> va.pt_4k[x] != vb.iommu_4k[y]
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.iommu_4k[x], vb.pt_4k[y]]
        va.iommu_4k.dom().contains(x) && vb.pt_4k.dom().contains(y) ==> va.iommu_4k[x] != vb.pt_4k[y]
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.iommu_4k[x], vb.iommu_4k[y]]
        va.iommu_4k.dom().contains(x) && vb.iommu_4k.dom().contains(y) ==> va.iommu_4k[x] != vb.iommu_4k[y]
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_2m[x], vb.pt_2m[y]]
        va.pt_2m.dom().contains(x) && vb.pt_2m.dom().contains(y) ==> va.pt_2m[x] != vb.pt_2m[y]
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_2m[x], vb.pt_4k[y]]
        va.pt_2m.dom().contains(x) && vb.pt_4k.dom().contains(y) ==> !in_2m_frame(va.pt_2m[x], vb.pt_4k[y])
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_4k[x], vb.pt_2m[y]]
        va.pt_4k.dom().contains(x) && vb.pt_2m.dom().contains(y) ==> !in_2m_frame(vb.pt_2m[y], va.pt_4k[x])
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_2m[x], vb.iommu_4k[y]]
        va.pt_2m.dom().contains(x) && vb.iommu_4k.dom().contains(y) ==> !in_2m_frame(va.pt_2m[x], vb.iommu_4k[y])
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.iommu_4k[x], vb.pt_2m[y]]
        va.iommu_4k.dom().contains(x) && vb.pt_2m.dom().contains(y) ==> !in_2m_frame(vb.pt_2m[y], va.iommu_4k[x])
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_1g[x], vb.pt_1g[y]]
        va.pt_1g.dom().contains(x) && vb.pt_1g.dom().contains(y) ==> va.pt_1g[x] != vb.pt_1g[y]
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_1g[x], vb.pt_4k[y]]
        va.pt_1g.dom().contains(x) && vb.pt_4k.dom().contains(y) ==> !in_1g_frame(va.pt_1g[x], vb.pt_4k[y])
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_4k[x], vb.pt_1g[y]]
        va.pt_4k.dom().contains(x) && vb.pt_1g.dom().contains(y) ==> !in_1g_frame(vb.pt_1g[y], va.pt_4k[x])
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_1g[x], vb.iommu_4k[y]]
        va.pt_1g.dom().contains(x) && vb.iommu_4k.dom().contains(y) ==> !in_1g_frame(va.pt_1g[x], vb.iommu_4k[y])
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.iommu_4k[x], vb.pt_1g[y]]
        va.iommu_4k.dom().contains(x) && vb.pt_1g.dom().contains(y) ==> !in_1g_frame(vb.pt_1g[y], va.iommu_4k[x])
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_1g[x], vb.pt_2m[y]]
        va.pt_1g.dom().contains(x) && vb.pt_2m.dom().contains(y) ==> !in_1g_frame(va.pt_1g[x], vb.pt_2m[y])
    &&& forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger va.pt_2m[x], vb.pt_1g[y]]
        va.pt_2m.dom().contains(x) && vb.pt_1g.dom().contains(y) ==> !in_1g_frame(vb.pt_1g[y], va.pt_2m[x])
}

/// A step that leaves the memory views of `a` and `b` unchanged preserves `memory_iso`.
pub proof fn memory_view_unchanged_implies_memory_iso_preserved(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires memory_view(new_u, a) == memory_view(old_u, a), memory_view(new_u, b) == memory_view(old_u, b), memory_iso(old_u, a, b),
    ensures memory_iso(new_u, a, b),
{}

/// A step that keeps every process and its owner, the subtree of `root`, and the page-table 4K, 2M, and 1G and IOMMU-table 4K mappings of every process of `root` leaves the memory view of `root` unchanged.
pub proof fn process_mappings_unchanged_implies_memory_view_unchanged(old_u: KernelU, new_u: KernelU, root: RwLockContainerPtr)
    requires
        new_u.prc_mp.dom() =~= old_u.prc_mp.dom(),
        new_u.ctn_mp[root].subtree_set =~= old_u.ctn_mp[root].subtree_set,
        forall|p: RwLockProcessPtr| #![trigger new_u.prc_mp[p]] old_u.prc_mp.dom().contains(p) ==> {
            &&& new_u.prc_mp[p].owning_ctn == old_u.prc_mp[p].owning_ctn
            &&& in_domain(old_u, root, old_u.prc_mp[p].owning_ctn) ==> {
                &&& (new_u.prc_mp[p].pt is Some) == (old_u.prc_mp[p].pt is Some)
                &&& new_u.prc_mp[p].pt->Some_0.mapping_4k == old_u.prc_mp[p].pt->Some_0.mapping_4k
                &&& new_u.prc_mp[p].pt->Some_0.mapping_2m == old_u.prc_mp[p].pt->Some_0.mapping_2m
                &&& new_u.prc_mp[p].pt->Some_0.mapping_1g == old_u.prc_mp[p].pt->Some_0.mapping_1g
                &&& (new_u.prc_mp[p].it is Some) == (old_u.prc_mp[p].it is Some)
                &&& new_u.prc_mp[p].it->Some_0.mapping_4k == old_u.prc_mp[p].it->Some_0.mapping_4k
            }
        },
    ensures memory_view(new_u, root) == memory_view(old_u, root),
{}

/// A step after which every entry of the memory view of `b` is an entry it had before, and every entry of the memory
/// view of `a` is an entry it had before or maps a frame that no entry of the old view of `b` shares or covers,
/// preserves `memory_iso`.
pub proof fn memory_view_entries_kept_or_outside_other_view_implies_memory_iso(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        memory_iso(old_u, a, b),
        forall|y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, b).pt_4k.dom().contains(y)]
            memory_view(new_u, b).pt_4k.dom().contains(y) ==> memory_view(old_u, b).pt_4k.dom().contains(y) && memory_view(old_u, b).pt_4k[y] == memory_view(new_u, b).pt_4k[y],
        forall|y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, b).iommu_4k.dom().contains(y)]
            memory_view(new_u, b).iommu_4k.dom().contains(y) ==> memory_view(old_u, b).iommu_4k.dom().contains(y) && memory_view(old_u, b).iommu_4k[y] == memory_view(new_u, b).iommu_4k[y],
        forall|y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, b).pt_2m.dom().contains(y)]
            memory_view(new_u, b).pt_2m.dom().contains(y) ==> memory_view(old_u, b).pt_2m.dom().contains(y) && memory_view(old_u, b).pt_2m[y] == memory_view(new_u, b).pt_2m[y],
        forall|y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, b).pt_1g.dom().contains(y)]
            memory_view(new_u, b).pt_1g.dom().contains(y) ==> memory_view(old_u, b).pt_1g.dom().contains(y) && memory_view(old_u, b).pt_1g[y] == memory_view(new_u, b).pt_1g[y],
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_4k[x], memory_view(old_u, b).pt_4k[y]]
            memory_view(new_u, a).pt_4k.dom().contains(x) && !(memory_view(old_u, a).pt_4k.dom().contains(x) && memory_view(old_u, a).pt_4k[x] == memory_view(new_u, a).pt_4k[x]) && memory_view(old_u, b).pt_4k.dom().contains(y)
                ==> memory_view(new_u, a).pt_4k[x] != memory_view(old_u, b).pt_4k[y],
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_4k[x], memory_view(old_u, b).iommu_4k[y]]
            memory_view(new_u, a).pt_4k.dom().contains(x) && !(memory_view(old_u, a).pt_4k.dom().contains(x) && memory_view(old_u, a).pt_4k[x] == memory_view(new_u, a).pt_4k[x]) && memory_view(old_u, b).iommu_4k.dom().contains(y)
                ==> memory_view(new_u, a).pt_4k[x] != memory_view(old_u, b).iommu_4k[y],
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_4k[x], memory_view(old_u, b).pt_2m[y]]
            memory_view(new_u, a).pt_4k.dom().contains(x) && !(memory_view(old_u, a).pt_4k.dom().contains(x) && memory_view(old_u, a).pt_4k[x] == memory_view(new_u, a).pt_4k[x]) && memory_view(old_u, b).pt_2m.dom().contains(y)
                ==> !in_2m_frame(memory_view(old_u, b).pt_2m[y], memory_view(new_u, a).pt_4k[x]),
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).iommu_4k[x], memory_view(old_u, b).pt_4k[y]]
            memory_view(new_u, a).iommu_4k.dom().contains(x) && !(memory_view(old_u, a).iommu_4k.dom().contains(x) && memory_view(old_u, a).iommu_4k[x] == memory_view(new_u, a).iommu_4k[x]) && memory_view(old_u, b).pt_4k.dom().contains(y)
                ==> memory_view(new_u, a).iommu_4k[x] != memory_view(old_u, b).pt_4k[y],
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).iommu_4k[x], memory_view(old_u, b).iommu_4k[y]]
            memory_view(new_u, a).iommu_4k.dom().contains(x) && !(memory_view(old_u, a).iommu_4k.dom().contains(x) && memory_view(old_u, a).iommu_4k[x] == memory_view(new_u, a).iommu_4k[x]) && memory_view(old_u, b).iommu_4k.dom().contains(y)
                ==> memory_view(new_u, a).iommu_4k[x] != memory_view(old_u, b).iommu_4k[y],
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).iommu_4k[x], memory_view(old_u, b).pt_2m[y]]
            memory_view(new_u, a).iommu_4k.dom().contains(x) && !(memory_view(old_u, a).iommu_4k.dom().contains(x) && memory_view(old_u, a).iommu_4k[x] == memory_view(new_u, a).iommu_4k[x]) && memory_view(old_u, b).pt_2m.dom().contains(y)
                ==> !in_2m_frame(memory_view(old_u, b).pt_2m[y], memory_view(new_u, a).iommu_4k[x]),
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_2m[x], memory_view(old_u, b).pt_2m[y]]
            memory_view(new_u, a).pt_2m.dom().contains(x) && !(memory_view(old_u, a).pt_2m.dom().contains(x) && memory_view(old_u, a).pt_2m[x] == memory_view(new_u, a).pt_2m[x]) && memory_view(old_u, b).pt_2m.dom().contains(y)
                ==> memory_view(new_u, a).pt_2m[x] != memory_view(old_u, b).pt_2m[y],
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_2m[x], memory_view(old_u, b).pt_4k[y]]
            memory_view(new_u, a).pt_2m.dom().contains(x) && !(memory_view(old_u, a).pt_2m.dom().contains(x) && memory_view(old_u, a).pt_2m[x] == memory_view(new_u, a).pt_2m[x]) && memory_view(old_u, b).pt_4k.dom().contains(y)
                ==> !in_2m_frame(memory_view(new_u, a).pt_2m[x], memory_view(old_u, b).pt_4k[y]),
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_2m[x], memory_view(old_u, b).iommu_4k[y]]
            memory_view(new_u, a).pt_2m.dom().contains(x) && !(memory_view(old_u, a).pt_2m.dom().contains(x) && memory_view(old_u, a).pt_2m[x] == memory_view(new_u, a).pt_2m[x]) && memory_view(old_u, b).iommu_4k.dom().contains(y)
                ==> !in_2m_frame(memory_view(new_u, a).pt_2m[x], memory_view(old_u, b).iommu_4k[y]),
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_4k[x], memory_view(old_u, b).pt_1g[y]]
            memory_view(new_u, a).pt_4k.dom().contains(x) && !(memory_view(old_u, a).pt_4k.dom().contains(x) && memory_view(old_u, a).pt_4k[x] == memory_view(new_u, a).pt_4k[x]) && memory_view(old_u, b).pt_1g.dom().contains(y)
                ==> !in_1g_frame(memory_view(old_u, b).pt_1g[y], memory_view(new_u, a).pt_4k[x]),
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).iommu_4k[x], memory_view(old_u, b).pt_1g[y]]
            memory_view(new_u, a).iommu_4k.dom().contains(x) && !(memory_view(old_u, a).iommu_4k.dom().contains(x) && memory_view(old_u, a).iommu_4k[x] == memory_view(new_u, a).iommu_4k[x]) && memory_view(old_u, b).pt_1g.dom().contains(y)
                ==> !in_1g_frame(memory_view(old_u, b).pt_1g[y], memory_view(new_u, a).iommu_4k[x]),
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_2m[x], memory_view(old_u, b).pt_1g[y]]
            memory_view(new_u, a).pt_2m.dom().contains(x) && !(memory_view(old_u, a).pt_2m.dom().contains(x) && memory_view(old_u, a).pt_2m[x] == memory_view(new_u, a).pt_2m[x]) && memory_view(old_u, b).pt_1g.dom().contains(y)
                ==> !in_1g_frame(memory_view(old_u, b).pt_1g[y], memory_view(new_u, a).pt_2m[x]),
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_1g[x], memory_view(old_u, b).pt_1g[y]]
            memory_view(new_u, a).pt_1g.dom().contains(x) && !(memory_view(old_u, a).pt_1g.dom().contains(x) && memory_view(old_u, a).pt_1g[x] == memory_view(new_u, a).pt_1g[x]) && memory_view(old_u, b).pt_1g.dom().contains(y)
                ==> memory_view(new_u, a).pt_1g[x] != memory_view(old_u, b).pt_1g[y],
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_1g[x], memory_view(old_u, b).pt_4k[y]]
            memory_view(new_u, a).pt_1g.dom().contains(x) && !(memory_view(old_u, a).pt_1g.dom().contains(x) && memory_view(old_u, a).pt_1g[x] == memory_view(new_u, a).pt_1g[x]) && memory_view(old_u, b).pt_4k.dom().contains(y)
                ==> !in_1g_frame(memory_view(new_u, a).pt_1g[x], memory_view(old_u, b).pt_4k[y]),
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_1g[x], memory_view(old_u, b).iommu_4k[y]]
            memory_view(new_u, a).pt_1g.dom().contains(x) && !(memory_view(old_u, a).pt_1g.dom().contains(x) && memory_view(old_u, a).pt_1g[x] == memory_view(new_u, a).pt_1g[x]) && memory_view(old_u, b).iommu_4k.dom().contains(y)
                ==> !in_1g_frame(memory_view(new_u, a).pt_1g[x], memory_view(old_u, b).iommu_4k[y]),
        forall|x: (RwLockProcessPtr, VAddr), y: (RwLockProcessPtr, VAddr)| #![trigger memory_view(new_u, a).pt_1g[x], memory_view(old_u, b).pt_2m[y]]
            memory_view(new_u, a).pt_1g.dom().contains(x) && !(memory_view(old_u, a).pt_1g.dom().contains(x) && memory_view(old_u, a).pt_1g[x] == memory_view(new_u, a).pt_1g[x]) && memory_view(old_u, b).pt_2m.dom().contains(y)
                ==> !in_1g_frame(memory_view(new_u, a).pt_1g[x], memory_view(old_u, b).pt_2m[y]),
    ensures memory_iso(new_u, a, b),
{}

/// No endpoint is held by threads of both domains, no endpoint held by a thread of one domain is owned
/// by the other domain, and no endpoint held by a thread of one domain queues a thread of the other.
pub open spec fn endpoint_iso(u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr) -> bool {
    &&& forall|e: RwLockEndpointPtr, t1: RwLockThreadPtr, i1: EndpointIdx, t2: RwLockThreadPtr, i2: EndpointIdx|
        #![trigger u.edp_mp[e].owning_thrds.contains((t1, i1)), u.edp_mp[e].owning_thrds.contains((t2, i2))]
        u.edp_mp.dom().contains(e) && u.edp_mp[e].owning_thrds.contains((t1, i1)) && u.edp_mp[e].owning_thrds.contains((t2, i2))
        && in_domain(u, a, u.thrd_mp[t1].owning_ctn) ==> !in_domain(u, b, u.thrd_mp[t2].owning_ctn)
    &&& forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx| #![trigger u.edp_mp[e].owning_thrds.contains((t, i))]
        u.edp_mp.dom().contains(e) && u.edp_mp[e].owning_thrds.contains((t, i)) ==> {
            &&& in_domain(u, a, u.thrd_mp[t].owning_ctn) ==> !in_domain(u, b, u.edp_mp[e].owning_ctn)
            &&& in_domain(u, b, u.thrd_mp[t].owning_ctn) ==> !in_domain(u, a, u.edp_mp[e].owning_ctn)
        }
    &&& forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx, j: int|
        #![trigger u.edp_mp[e].owning_thrds.contains((t, i)), u.edp_mp[e].queue[j]]
        u.edp_mp.dom().contains(e) && u.edp_mp[e].owning_thrds.contains((t, i)) && 0 <= j < u.edp_mp[e].queue.len() ==> {
            &&& in_domain(u, a, u.thrd_mp[t].owning_ctn) ==> !in_domain(u, b, u.thrd_mp[u.edp_mp[e].queue[j]].owning_ctn)
            &&& in_domain(u, b, u.thrd_mp[t].owning_ctn) ==> !in_domain(u, a, u.thrd_mp[u.edp_mp[e].queue[j]].owning_ctn)
        }
}

/// Every thread in IPC transit whose live partner is a thread of `x` lies outside `y`.
pub open spec fn inflight_iso(u: KernelU, x: RwLockContainerPtr, y: RwLockContainerPtr) -> bool {
    forall|d: RwLockThreadPtr| #![trigger u.thrd_mp[d].state] u.thrd_mp.dom().contains(d) && u.thrd_mp[d].state is IPC_TRANSIT ==> {
        let partner = u.thrd_mp[d].state->IPC_TRANSIT_partner;
        u.thrd_mp.dom().contains(partner) && in_domain(u, x, u.thrd_mp[partner].owning_ctn) ==> !in_domain(u, y, u.thrd_mp[d].owning_ctn)
    }
}

/// Isolation between the container subtrees rooted at `a` and `b`.
pub open spec fn isolated(u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr) -> bool {
    &&& domains_disjoint(u, a, b)
    &&& domain_no_iommu_huge(u, a)
    &&& domain_no_iommu_huge(u, b)
    &&& memory_iso(u, a, b)
    &&& endpoint_iso(u, a, b)
    &&& inflight_iso(u, a, b)
    &&& inflight_iso(u, b, a)
}

/// A step that leaves the views of `a` and `b` unchanged preserves the isolation between them.
pub proof fn domain_views_unchanged_implies_isolated_preserved(old_u: KernelU, new_u: KernelU, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        kernel_u_ownership_wf(new_u),
        isolated(old_u, a, b),
        domain_view(new_u, a) == domain_view(old_u, a),
        domain_view(new_u, b) == domain_view(old_u, b),
    ensures isolated(new_u, a, b),
{
    assert(domain_view(old_u, a).containers.dom().contains(a) && domain_view(old_u, b).containers.dom().contains(b));
    assert(domain_view(new_u, a).containers[a] == new_u.ctn_mp[a] && domain_view(old_u, a).containers[a] == old_u.ctn_mp[a]);
    assert(domain_view(new_u, b).containers[b] == new_u.ctn_mp[b] && domain_view(old_u, b).containers[b] == old_u.ctn_mp[b]);
    assert forall|p: RwLockProcessPtr| #![trigger new_u.prc_mp[p]] new_u.prc_mp.dom().contains(p) && (in_domain(new_u, a, new_u.prc_mp[p].owning_ctn) || in_domain(new_u, b, new_u.prc_mp[p].owning_ctn))
        implies old_u.prc_mp.dom().contains(p) && old_u.prc_mp[p] == new_u.prc_mp[p] by {
        if in_domain(new_u, a, new_u.prc_mp[p].owning_ctn) {
            assert(domain_view(new_u, a).processes.dom().contains(p));
            assert(domain_view(new_u, a).processes[p] == new_u.prc_mp[p] && domain_view(old_u, a).processes[p] == old_u.prc_mp[p]);
        } else {
            assert(domain_view(new_u, b).processes.dom().contains(p));
            assert(domain_view(new_u, b).processes[p] == new_u.prc_mp[p] && domain_view(old_u, b).processes[p] == old_u.prc_mp[p]);
        }
    };
    assert forall|p: RwLockProcessPtr| #![trigger old_u.prc_mp[p]] old_u.prc_mp.dom().contains(p) && (in_domain(old_u, a, old_u.prc_mp[p].owning_ctn) || in_domain(old_u, b, old_u.prc_mp[p].owning_ctn))
        implies new_u.prc_mp.dom().contains(p) && new_u.prc_mp[p] == old_u.prc_mp[p] by {
        if in_domain(old_u, a, old_u.prc_mp[p].owning_ctn) { assert(domain_view(old_u, a).processes.dom().contains(p)); } else { assert(domain_view(old_u, b).processes.dom().contains(p)); }
    };
    assert forall|t: RwLockThreadPtr| #![trigger new_u.thrd_mp[t]] new_u.thrd_mp.dom().contains(t) && (in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) || in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn))
        implies old_u.thrd_mp.dom().contains(t) && old_u.thrd_mp[t] == new_u.thrd_mp[t] by {
        if in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) {
            assert(domain_view(new_u, a).threads.dom().contains(t));
            assert(domain_view(new_u, a).threads[t] == new_u.thrd_mp[t] && domain_view(old_u, a).threads[t] == old_u.thrd_mp[t]);
        } else {
            assert(domain_view(new_u, b).threads.dom().contains(t));
            assert(domain_view(new_u, b).threads[t] == new_u.thrd_mp[t] && domain_view(old_u, b).threads[t] == old_u.thrd_mp[t]);
        }
    };
    assert(memory_view(new_u, a) =~~= memory_view(old_u, a) && memory_view(new_u, b) =~~= memory_view(old_u, b));
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
    assert forall|e: RwLockEndpointPtr, t1: RwLockThreadPtr, i1: EndpointIdx, t2: RwLockThreadPtr, i2: EndpointIdx|
        #![trigger new_u.edp_mp[e].owning_thrds.contains((t1, i1)), new_u.edp_mp[e].owning_thrds.contains((t2, i2))]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t1, i1)) && new_u.edp_mp[e].owning_thrds.contains((t2, i2))
        && in_domain(new_u, a, new_u.thrd_mp[t1].owning_ctn) implies !in_domain(new_u, b, new_u.thrd_mp[t2].owning_ctn) by {
        reveal(kernel_u_endpoint_ownership_wf);
    };
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx| #![trigger new_u.edp_mp[e].owning_thrds.contains((t, i))]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t, i))
        implies (in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, b, new_u.edp_mp[e].owning_ctn))
            && (in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, a, new_u.edp_mp[e].owning_ctn)) by {
        reveal(kernel_u_endpoint_ownership_wf);
        if in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) && in_domain(new_u, b, new_u.edp_mp[e].owning_ctn) {
            assert(domain_view(new_u, a).held_endpoints[t][i as int] == domain_view(old_u, a).held_endpoints[t][i as int]);
        }
        if in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) && in_domain(new_u, a, new_u.edp_mp[e].owning_ctn) {
            assert(domain_view(new_u, b).held_endpoints[t][i as int] == domain_view(old_u, b).held_endpoints[t][i as int]);
        }
    };
    assert forall|e: RwLockEndpointPtr, t: RwLockThreadPtr, i: EndpointIdx, j: int| #![trigger new_u.edp_mp[e].owning_thrds.contains((t, i)), new_u.edp_mp[e].queue[j]]
        new_u.edp_mp.dom().contains(e) && new_u.edp_mp[e].owning_thrds.contains((t, i)) && 0 <= j < new_u.edp_mp[e].queue.len()
        implies (in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, b, new_u.thrd_mp[new_u.edp_mp[e].queue[j]].owning_ctn))
            && (in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) ==> !in_domain(new_u, a, new_u.thrd_mp[new_u.edp_mp[e].queue[j]].owning_ctn)) by {
        reveal(kernel_u_endpoint_ownership_wf);
        if in_domain(new_u, a, new_u.thrd_mp[t].owning_ctn) { assert(domain_view(new_u, a).held_endpoints[t][i as int] == domain_view(old_u, a).held_endpoints[t][i as int]); }
        if in_domain(new_u, b, new_u.thrd_mp[t].owning_ctn) { assert(domain_view(new_u, b).held_endpoints[t][i as int] == domain_view(old_u, b).held_endpoints[t][i as int]); }
    };
}

} // verus!
