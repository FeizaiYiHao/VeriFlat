use vstd::prelude::*;
use crate::*;

// Platform implementation: send an NMI, invalidate the specified non-global
// PCID, or `len` addresses of it 4K or 2M apart by `stride_2m` from `start_va`, on the
// target CPU without taking locks, and wait for completion; the local forms run
// INVPCID on this CPU.
unsafe extern "C" {
    fn veriflat_remote_flush_pcid(cpu_id: usize, pcid: usize);
    fn veriflat_local_flush_all_pcids();
    fn veriflat_local_flush_va_range(pcid: usize, start_va: usize, len: usize, stride_2m: bool);
    fn veriflat_remote_flush_va_range(cpu_id: usize, pcid: usize, start_va: usize, len: usize, stride_2m: bool);
}

verus! {
impl CpuTLB {
    /// The remote cpu may refill the TLB and paging-structure cache of `(cpu_id, pcid)` at once with what it may cache in `k`,
    /// the kernel state whose TLB this is. The remote cpu takes the flush in its NMI handler, which drains its store buffer.
    /// The NMI is raised and taken within this call, so when it returns the target is not halted (the NMI ended a `hlt`, or
    /// its handler skipped the `hlt` of an `sti; hlt` it interrupted); the rest of the target's interrupt state is as it was.
    // TCB: the remote INVPCID single-context flush, run in the target cpu's NMI handler.
    #[verifier::external_body]
    pub fn flush_remote_pcid(&mut self, cpu_id: CpuId, pcid: Pcid, Ghost(k): Ghost<KernelK>, Tracked(cpu_op): Tracked<&mut CpuOpArray>, Tracked(lctx): Tracked<&LocalContext>)
        requires
            old(self).inv(),
            k.cpu_tlb == *old(self),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id != lctx.cpu_id(),
            pcid_valid(pcid),
            pcid != KERNEL_DEFAULT_PCID,
            lctx.lock_phase() is Release,
        ensures
            final(self).inv(),
            final(self).view() == old(self).view().insert((cpu_id, pcid), final(self).spec_index((cpu_id, pcid))),
            final(self).structure_caches() == old(self).structure_caches().insert((cpu_id, pcid), final(self).structure_cache((cpu_id, pcid))),
            cpu_tlb_subset_of_cacheable(k, cpu_id, pcid, final(self).spec_index((cpu_id, pcid)), final(self).structure_cache((cpu_id, pcid))),
            forall|c: CpuId, p: Pcid|
                #![trigger final(self).spec_index((c, p))] #![trigger old(self).spec_index((c, p))] #![trigger final(self).structure_cache((c, p))] #![trigger old(self).structure_cache((c, p))]
                index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid)
                    ==> final(self).spec_index((c, p)) == old(self).spec_index((c, p)) && final(self).structure_cache((c, p)) == old(self).structure_cache((c, p)),
            final(cpu_op).view() == old(cpu_op).view(),
            final(cpu_op).store_buffers() == old(cpu_op).store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
            final(cpu_op).interrupts() == old(cpu_op).interrupts().update(cpu_id as int, CpuInterruptState { halted: false, ..old(cpu_op).interrupts()[cpu_id as int] }),
            final(cpu_op).halt_decided() == old(cpu_op).halt_decided(),
    {
        unsafe { veriflat_remote_flush_pcid(cpu_id, pcid); }
        self.cpu_tlbs = Ghost(self.cpu_tlbs.view().insert((cpu_id, pcid), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() }));
        self.structure_caches = Ghost(self.structure_caches.view().insert((cpu_id, pcid), PagingStructureCache { l4_entries: Map::empty(), l3_entries: Map::empty(), l2_entries: Map::empty() }));
    }

    /// INVPCID individual-address invalidations on this cpu of the `len` addresses, 4K or 2M apart by `stride_2m`, from
    /// `start_va` under `pcid`: they drop the translations of those addresses and the paging-structure-cache entries used to
    /// translate them, and, unlike INVLPG, may leave every other entry of `pcid` (Intel SDM Vol. 3A, "Operations that
    /// Invalidate TLBs and Paging-Structure Caches"). If this cpu runs `pcid` in `k`, the kernel state whose TLB this is, the
    /// walker may refill at once, and it may start at a paging-structure-cache entry instead of the root, also at one the table no
    /// longer resolves ("Using the Paging-Structure Caches to Translate Linear Addresses"). That such a walk loads nothing stale
    /// is not assumed here; the kernel proves it at the call.
    // TCB: the local INVPCID individual-address invalidations of the range.
    #[verifier::external_body]
    pub fn flush_local_va_range(&mut self, cpu_id: CpuId, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool, Ghost(k): Ghost<KernelK>, Tracked(lctx): Tracked<&LocalContext>)
        requires
            old(self).inv(),
            k.cpu_tlb == *old(self),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == lctx.cpu_id(),
            pcid_valid(pcid),
            pcid != KERNEL_DEFAULT_PCID,
            va_4k_valid(start_va),
            stride_2m ==> va_2m_valid(start_va),
            1 <= len < 0x4000,
            lctx.lock_phase() is Release,
        ensures
            final(self).inv(),
            final(self).view() == old(self).view().insert((cpu_id, pcid), final(self).spec_index((cpu_id, pcid))),
            final(self).structure_caches() == old(self).structure_caches().insert((cpu_id, pcid), final(self).structure_cache((cpu_id, pcid))),
            cpu_tlb_va_range_flushed_kept_or_walked(k, cpu_id, pcid, start_va, len, stride_2m, old(self).spec_index((cpu_id, pcid)), final(self).spec_index((cpu_id, pcid)),
                old(self).structure_cache((cpu_id, pcid)), final(self).structure_cache((cpu_id, pcid))),
            forall|c: CpuId, p: Pcid|
                #![trigger final(self).spec_index((c, p))] #![trigger old(self).spec_index((c, p))] #![trigger final(self).structure_cache((c, p))] #![trigger old(self).structure_cache((c, p))]
                index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid)
                    ==> final(self).spec_index((c, p)) == old(self).spec_index((c, p)) && final(self).structure_cache((c, p)) == old(self).structure_cache((c, p)),
    {
        unsafe { veriflat_local_flush_va_range(pcid, start_va, len, stride_2m); }
        let ghost old_tlb = self.cpu_tlbs.view().index((cpu_id, pcid));
        self.cpu_tlbs = Ghost(self.cpu_tlbs.view().insert((cpu_id, pcid), SingleTLB {
            tlb_4k: old_tlb.tlb_4k.restrict(old_tlb.tlb_4k.dom().filter(|va: VAddr| !va_range_flush_drops_4k(start_va, len, stride_2m, va))),
            tlb_2m: old_tlb.tlb_2m.restrict(old_tlb.tlb_2m.dom().filter(|va: VAddr| !va_range_flush_drops_2m(start_va, len, stride_2m, va))),
            tlb_1g: old_tlb.tlb_1g.restrict(old_tlb.tlb_1g.dom().filter(|va: VAddr| !va_range_flush_drops_1g(start_va, len, stride_2m, va))),
        }));
        let ghost old_cache = self.structure_caches.view().index((cpu_id, pcid));
        self.structure_caches = Ghost(self.structure_caches.view().insert((cpu_id, pcid), PagingStructureCache {
            l4_entries: old_cache.l4_entries.restrict(old_cache.l4_entries.dom().filter(|l4i: L4Index| !va_range_flush_drops_l4_entry(start_va, len, stride_2m, l4i))),
            l3_entries: old_cache.l3_entries.restrict(old_cache.l3_entries.dom().filter(|idx: (L4Index, L3Index)| !va_range_flush_drops_1g(start_va, len, stride_2m, spec_index2va((idx.0, idx.1, 0, 0))))),
            l2_entries: old_cache.l2_entries.restrict(old_cache.l2_entries.dom().filter(|idx: (L4Index, L3Index, L2Index)| !va_range_flush_drops_2m(start_va, len, stride_2m, spec_index2va((idx.0, idx.1, idx.2, 0))))),
        }));
    }

    /// The remote form of `flush_local_va_range`: cpu `cpu_id` runs the invalidations in its NMI handler, which drains its
    /// store buffer; as for `flush_remote_pcid`, the target is not halted when this call returns.
    // TCB: the remote INVPCID individual-address invalidations, run in the target cpu's NMI handler.
    #[verifier::external_body]
    pub fn flush_remote_va_range(&mut self, cpu_id: CpuId, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool, Ghost(k): Ghost<KernelK>, Tracked(cpu_op): Tracked<&mut CpuOpArray>,
        Tracked(lctx): Tracked<&LocalContext>)
        requires
            old(self).inv(),
            k.cpu_tlb == *old(self),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id != lctx.cpu_id(),
            pcid_valid(pcid),
            pcid != KERNEL_DEFAULT_PCID,
            va_4k_valid(start_va),
            stride_2m ==> va_2m_valid(start_va),
            1 <= len < 0x4000,
            lctx.lock_phase() is Release,
        ensures
            final(self).inv(),
            final(self).view() == old(self).view().insert((cpu_id, pcid), final(self).spec_index((cpu_id, pcid))),
            final(self).structure_caches() == old(self).structure_caches().insert((cpu_id, pcid), final(self).structure_cache((cpu_id, pcid))),
            cpu_tlb_va_range_flushed_kept_or_walked(k, cpu_id, pcid, start_va, len, stride_2m, old(self).spec_index((cpu_id, pcid)), final(self).spec_index((cpu_id, pcid)),
                old(self).structure_cache((cpu_id, pcid)), final(self).structure_cache((cpu_id, pcid))),
            forall|c: CpuId, p: Pcid|
                #![trigger final(self).spec_index((c, p))] #![trigger old(self).spec_index((c, p))] #![trigger final(self).structure_cache((c, p))] #![trigger old(self).structure_cache((c, p))]
                index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p != pcid)
                    ==> final(self).spec_index((c, p)) == old(self).spec_index((c, p)) && final(self).structure_cache((c, p)) == old(self).structure_cache((c, p)),
            final(cpu_op).view() == old(cpu_op).view(),
            final(cpu_op).store_buffers() == old(cpu_op).store_buffers().insert(cpu_id, Set::<PendingStore>::empty()),
            final(cpu_op).interrupts() == old(cpu_op).interrupts().update(cpu_id as int, CpuInterruptState { halted: false, ..old(cpu_op).interrupts()[cpu_id as int] }),
            final(cpu_op).halt_decided() == old(cpu_op).halt_decided(),
    {
        unsafe { veriflat_remote_flush_va_range(cpu_id, pcid, start_va, len, stride_2m); }
        let ghost old_tlb = self.cpu_tlbs.view().index((cpu_id, pcid));
        self.cpu_tlbs = Ghost(self.cpu_tlbs.view().insert((cpu_id, pcid), SingleTLB {
            tlb_4k: old_tlb.tlb_4k.restrict(old_tlb.tlb_4k.dom().filter(|va: VAddr| !va_range_flush_drops_4k(start_va, len, stride_2m, va))),
            tlb_2m: old_tlb.tlb_2m.restrict(old_tlb.tlb_2m.dom().filter(|va: VAddr| !va_range_flush_drops_2m(start_va, len, stride_2m, va))),
            tlb_1g: old_tlb.tlb_1g.restrict(old_tlb.tlb_1g.dom().filter(|va: VAddr| !va_range_flush_drops_1g(start_va, len, stride_2m, va))),
        }));
        let ghost old_cache = self.structure_caches.view().index((cpu_id, pcid));
        self.structure_caches = Ghost(self.structure_caches.view().insert((cpu_id, pcid), PagingStructureCache {
            l4_entries: old_cache.l4_entries.restrict(old_cache.l4_entries.dom().filter(|l4i: L4Index| !va_range_flush_drops_l4_entry(start_va, len, stride_2m, l4i))),
            l3_entries: old_cache.l3_entries.restrict(old_cache.l3_entries.dom().filter(|idx: (L4Index, L3Index)| !va_range_flush_drops_1g(start_va, len, stride_2m, spec_index2va((idx.0, idx.1, 0, 0))))),
            l2_entries: old_cache.l2_entries.restrict(old_cache.l2_entries.dom().filter(|idx: (L4Index, L3Index, L2Index)| !va_range_flush_drops_2m(start_va, len, stride_2m, spec_index2va((idx.0, idx.1, idx.2, 0))))),
        }));
    }

    /// Invalidate every non-default PCID of the calling cpu before it goes Off; each may hold at once what the cpu may cache
    /// under it in `k`, the kernel state whose TLB this is.
    // TCB: the local INVPCID of every non-default PCID before the cpu goes Off.
    #[verifier::external_body]
    pub fn flush_all_local_pcids(&mut self, cpu_id: CpuId, Ghost(k): Ghost<KernelK>, Tracked(lctx): Tracked<&LocalContext>)
        requires
            old(self).inv(),
            k.cpu_tlb == *old(self),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == lctx.cpu_id(),
            lctx.lock_phase() is Release,
        ensures
            final(self).inv(),
            final(self).view().dom() == old(self).view().dom(),
            forall|p: Pcid| #![trigger final(self).spec_index((cpu_id, p))] #![trigger final(self).structure_cache((cpu_id, p))] pcid_valid(p) && p != KERNEL_DEFAULT_PCID
                ==> cpu_tlb_subset_of_cacheable(k, cpu_id, p, final(self).spec_index((cpu_id, p)), final(self).structure_cache((cpu_id, p))),
            forall|key: (CpuId, Pcid)| #![trigger final(self).view()[key]] #![trigger final(self).structure_caches()[key]] old(self).view().dom().contains(key) && (key.0 != cpu_id || key.1 == KERNEL_DEFAULT_PCID)
                ==> final(self).view()[key] == old(self).view()[key] && final(self).structure_caches()[key] == old(self).structure_caches()[key],
            forall|c: CpuId, p: Pcid|
                #![trigger final(self).spec_index((c, p))] #![trigger old(self).spec_index((c, p))] #![trigger final(self).structure_cache((c, p))] #![trigger old(self).structure_cache((c, p))]
                index_valid(NUM_CPUS, c) && pcid_valid(p) && (c != cpu_id || p == KERNEL_DEFAULT_PCID)
                    ==> final(self).spec_index((c, p)) == old(self).spec_index((c, p)) && final(self).structure_cache((c, p)) == old(self).structure_cache((c, p)),
    {
        unsafe { veriflat_local_flush_all_pcids(); }
        let ghost old_tlbs = self.cpu_tlbs.view();
        let ghost old_caches = self.structure_caches.view();
        self.cpu_tlbs = Ghost(Map::new(old_tlbs.dom(), |k: (CpuId, Pcid)| if k.0 == cpu_id && k.1 != KERNEL_DEFAULT_PCID { SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() } } else { old_tlbs.index(k) }));
        self.structure_caches = Ghost(Map::new(old_caches.dom(), |k: (CpuId, Pcid)| if k.0 == cpu_id && k.1 != KERNEL_DEFAULT_PCID {
            PagingStructureCache { l4_entries: Map::empty(), l3_entries: Map::empty(), l2_entries: Map::empty() }
        } else { old_caches.index(k) }));
    }
}
}
