//! The CPU TLB invariant `cpu_translations_outside`: no translation that a cpu of `x` shows under a non-default PCID names a
//! byte `y` maps. U shows a cpu's TLB under a PCID only while the cpu may still use it, so these are every translation a
//! store of a cpu of `x` can go through. It is assumed for the first state of a trace and kept by every step
//! (`step_facts_implies_cpu_translations_outside`), from per-step facts proved per label (`cpu_tlb_steps`).
use vstd::prelude::*;
use crate::*;
use crate::ni::*;
use crate::iotlb::*;
use veriflat_noninterference::*;

verus! {
/// Cpu `c` shows under the non-default PCID `pcid` a translation of size `size` at `va` whose frame contains the byte `a`.
pub open spec fn cpu_tlb_entry_covers(u: KernelU, c: CpuId, pcid: Pcid, size: PageSize, va: VAddr, a: PAddr) -> bool {
    let tlb = tlb_of_size(u.cpu_tlb[(c, pcid)], size);
    &&& index_valid(NUM_CPUS, c) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.dom().contains((c, pcid)) && tlb.dom().contains(va)
    &&& tlb[va].addr <= a < tlb[va].addr + page_size_bytes(size)
}

/// No translation that a valid cpu of the domain rooted at `x` shows under a non-default PCID names a byte that `y` maps.
pub open spec fn cpu_translations_outside(u: KernelU, x: RwLockContainerPtr, y: RwLockContainerPtr) -> bool {
    forall|c: CpuId, pcid: Pcid, size: PageSize, va: VAddr, a: PAddr| #![trigger cpu_tlb_entry_covers(u, c, pcid, size, va, a), domain_maps_byte(u, y, a)]
        in_domain(u, x, u.cpu_arr[c as int].owning_ctn) && cpu_tlb_entry_covers(u, c, pcid, size, va, a) ==> !domain_maps_byte(u, y, a)
}

/// No translation that a valid cpu outside the domain rooted at `root` shows under a non-default PCID names the byte `a`.
pub open spec fn cpu_tlbs_outside_domain_free_byte(u: KernelU, root: RwLockContainerPtr, a: PAddr) -> bool {
    forall|c: CpuId, pcid: Pcid, size: PageSize, va: VAddr| #![trigger cpu_tlb_entry_covers(u, c, pcid, size, va, a)]
        !in_domain(u, root, u.cpu_arr[c as int].owning_ctn) ==> !cpu_tlb_entry_covers(u, c, pcid, size, va, a)
}

/// No 4K IOTLB translation, and no translation that a valid cpu outside the domain rooted at `root` shows under a non-default
/// PCID, names the byte `a`.
pub open spec fn translation_free_byte(u: KernelU, root: RwLockContainerPtr, a: PAddr) -> bool { iotlb_free_byte(u, a) && cpu_tlbs_outside_domain_free_byte(u, root, a) }

/// The translation of size `size` at `va` that cpu `c` shows under `pcid` names the frame of the leaf of that size at `va` of
/// the page table of the process `c` runs, whose PCID is `pcid`.
pub open spec fn cpu_tlb_entry_present_in_current_table(u: KernelU, c: CpuId, pcid: Pcid, size: PageSize, va: VAddr) -> bool {
    let p = u.cpu_arr[c as int].current_prc->Some_0;
    &&& u.cpu_arr[c as int].current_prc is Some && u.prc_mp.dom().contains(p) && u.prc_mp[p].pcid == pcid && u.prc_mp[p].pt is Some
    &&& table_of_size(u.prc_mp[p].pt->Some_0, size).dom().contains(va)
    &&& table_of_size(u.prc_mp[p].pt->Some_0, size)[va].addr == tlb_of_size(u.cpu_tlb[(c, pcid)], size)[va].addr
}

/// Every translation shown under `key` after the step was shown under `key` before at the same VA with the same frame, or names
/// the frame of a leaf of the page table of the process the key's cpu runs after the step.
pub open spec fn cpu_tlb_key_kept_or_present(old: KernelU, new: KernelU, key: (CpuId, Pcid)) -> bool {
    forall|size: PageSize, va: VAddr| #![trigger tlb_of_size(new.cpu_tlb[key], size).dom().contains(va)] tlb_of_size(new.cpu_tlb[key], size).dom().contains(va) ==> {
        ||| old.cpu_tlb.dom().contains(key) && tlb_of_size(old.cpu_tlb[key], size).dom().contains(va) && tlb_of_size(old.cpu_tlb[key], size)[va].addr == tlb_of_size(new.cpu_tlb[key], size)[va].addr
        ||| cpu_tlb_entry_present_in_current_table(new, key.0, key.1, size, va)
    }
}

/// Every translation that a valid cpu shows under a non-default PCID after the step is kept from before or names a leaf of its
/// cpu's current process.
pub open spec fn cpu_tlb_entries_kept_or_present(old: KernelU, new: KernelU) -> bool {
    forall|key: (CpuId, Pcid)| #![trigger new.cpu_tlb[key]]
        index_valid(NUM_CPUS, key.0) && key.1 != KERNEL_DEFAULT_PCID && new.cpu_tlb.dom().contains(key) ==> cpu_tlb_key_kept_or_present(old, new, key)
}

/// Every valid cpu of the domain rooted at `s` after the step was a cpu of it before, or was off.
pub open spec fn domain_cpus_not_gained(old: KernelU, new: KernelU, s: RwLockContainerPtr) -> bool {
    forall|c: CpuId| #![trigger in_domain(new, s, new.cpu_arr[c as int].owning_ctn)] index_valid(NUM_CPUS, c) && in_domain(new, s, new.cpu_arr[c as int].owning_ctn)
        ==> in_domain(old, s, old.cpu_arr[c as int].owning_ctn) || old.cpu_arr[c as int].state is Off
}

/// What a step needs to keep the CPU TLB invariant, for the domain rooted at `s` that takes it.
pub open spec fn cpu_tlb_step_facts(old: KernelU, new: KernelU, s: RwLockContainerPtr) -> bool {
    &&& cpu_tlb_entries_kept_or_present(old, new)
    &&& new.ctn_mp.dom().contains(s) ==> domain_cpus_not_gained(old, new, s)
}

/// Every valid cpu keeps its container across the step.
pub open spec fn cpu_owners_kept(old: KernelU, new: KernelU) -> bool {
    forall|c: CpuId| #![trigger new.cpu_arr[c as int]] index_valid(NUM_CPUS, c) ==> new.cpu_arr[c as int].owning_ctn == old.cpu_arr[c as int].owning_ctn
}

/// The frame the 4K share leaf of the thread on cpu `d` copies from outside the domain rooted at `y` overlaps no translation
/// that a valid cpu of `x` shows under a non-default PCID.
pub open spec fn share_4k_frame_outside_cpu_tlbs(u: KernelU, d: CpuId, y: RwLockContainerPtr, x: RwLockContainerPtr) -> bool {
    let f = share_4k_shared_frame(u, d);
    !in_domain(u, y, u.prc_mp[share_4k_source_process(u, d)].owning_ctn) ==> forall|c: CpuId, pcid: Pcid, size: PageSize, va: VAddr|
        #![trigger tlb_of_size(u.cpu_tlb[(c, pcid)], size)[va]]
        index_valid(NUM_CPUS, c) && in_domain(u, x, u.cpu_arr[c as int].owning_ctn) && pcid != KERNEL_DEFAULT_PCID && u.cpu_tlb.dom().contains((c, pcid))
            && tlb_of_size(u.cpu_tlb[(c, pcid)], size).dom().contains(va)
            ==> !(tlb_of_size(u.cpu_tlb[(c, pcid)], size)[va].addr < f + 0x1000 && f < tlb_of_size(u.cpu_tlb[(c, pcid)], size)[va].addr + page_size_bytes(size))
}

/// `tlb_of_size` is the facts crate's `single_tlb_entries_of_size`.
pub proof fn tlb_of_size_is_single_tlb_entries_of_size(tlb: SingleTLB, size: PageSize)
    ensures tlb_of_size(tlb, size) == single_tlb_entries_of_size(tlb, size),
{}

/// A well-formed state has one cpu record per cpu.
pub proof fn ownership_wf_implies_cpu_arr_len(u: KernelU)
    requires kernel_u_ownership_wf(u),
    ensures u.cpu_arr.len() == NUM_CPUS,
{ reveal(kernel_u_cpu_ownership_wf); }

/// A step that keeps every key's TLB keeps every translation.
pub proof fn cpu_tlbs_kept_implies_entries_kept_or_present(old: KernelU, new: KernelU)
    requires new.cpu_tlb == old.cpu_tlb,
    ensures cpu_tlb_entries_kept_or_present(old, new),
{}

/// A key whose TLB is empty after the step holds no translation.
pub proof fn cpu_tlb_emptied_implies_key_kept_or_present(old: KernelU, new: KernelU, key: (CpuId, Pcid))
    requires new.cpu_tlb[key].is_empty(),
    ensures cpu_tlb_key_kept_or_present(old, new, key),
{
    assert forall|size: PageSize, va: VAddr| #![trigger tlb_of_size(new.cpu_tlb[key], size).dom().contains(va)] !tlb_of_size(new.cpu_tlb[key], size).dom().contains(va) by {
        assert(new.cpu_tlb[key].tlb_4k().dom() == new.cpu_tlb[key].tlb_4k.dom());
        assert(new.cpu_tlb[key].tlb_2m().dom() == new.cpu_tlb[key].tlb_2m.dom());
        assert(new.cpu_tlb[key].tlb_1g().dom() == new.cpu_tlb[key].tlb_1g.dom());
    };
}

/// A key whose TLB after the step is the same as before keeps its translations.
pub proof fn cpu_tlb_unchanged_implies_key_kept_or_present(old: KernelU, new: KernelU, key: (CpuId, Pcid))
    requires old.cpu_tlb.dom().contains(key), new.cpu_tlb[key] == old.cpu_tlb[key],
    ensures cpu_tlb_key_kept_or_present(old, new, key),
{}

/// A non-default key whose TLB after the step holds only what its cpu may cache under it then holds only leaves of the page
/// table of the process the cpu runs.
pub proof fn cpu_tlb_cacheable_implies_key_kept_or_present(old: KernelU, new: KernelU, key: (CpuId, Pcid))
    requires key.1 != KERNEL_DEFAULT_PCID, cpu_tlb_subset_of_cacheable_u(new, key.0, key.1, new.cpu_tlb[key]),
    ensures cpu_tlb_key_kept_or_present(old, new, key),
{
    let tlb = new.cpu_tlb[key];
    assert(tlb.tlb_4k() == tlb.tlb_4k && tlb.tlb_2m() == tlb.tlb_2m && tlb.tlb_1g() == tlb.tlb_1g);
    let p = new.cpu_arr[key.0 as int].current_prc->Some_0;
    if new.cpu_arr[key.0 as int].current_prc is Some && new.prc_mp.dom().contains(p) && new.prc_mp[p].pcid == key.1 && new.prc_mp[p].pt is Some {
        let table = new.prc_mp[p].pt->Some_0;
        assert forall|size: PageSize, va: VAddr| #![trigger tlb_of_size(new.cpu_tlb[key], size).dom().contains(va)] tlb_of_size(new.cpu_tlb[key], size).dom().contains(va)
            implies cpu_tlb_entry_present_in_current_table(new, key.0, key.1, size, va) by {
            match size {
                PageSize::SZ4k => { assert(tlb.tlb_4k().dom().contains(va)); },
                PageSize::SZ2m => { assert(tlb.tlb_2m().dom().contains(va)); },
                PageSize::SZ1g => { assert(tlb.tlb_1g().dom().contains(va)); },
            }
        };
    } else { cpu_tlb_emptied_implies_key_kept_or_present(old, new, key); }
}

/// A non-default key whose TLB after a per-address flush holds what the flush kept of its old TLB and what its cpu may cache
/// keeps its translations or holds leaves of the page table of the process its cpu runs.
pub proof fn cpu_tlb_va_range_flushed_implies_key_kept_or_present(old: KernelU, new: KernelU, key: (CpuId, Pcid), start_va: VAddr, len: usize, stride_2m: bool)
    requires old.cpu_tlb.dom().contains(key), cpu_tlb_va_range_flushed_u(new, key.0, key.1, start_va, len, stride_2m, old.cpu_tlb[key], new.cpu_tlb[key]),
    ensures cpu_tlb_key_kept_or_present(old, new, key),
{
    let (tlb, otlb) = (new.cpu_tlb[key], old.cpu_tlb[key]);
    assert(tlb.tlb_4k() == tlb.tlb_4k && tlb.tlb_2m() == tlb.tlb_2m && tlb.tlb_1g() == tlb.tlb_1g);
    assert(otlb.tlb_4k() == otlb.tlb_4k && otlb.tlb_2m() == otlb.tlb_2m && otlb.tlb_1g() == otlb.tlb_1g);
    assert forall|size: PageSize, va: VAddr| #![trigger tlb_of_size(new.cpu_tlb[key], size).dom().contains(va)] tlb_of_size(new.cpu_tlb[key], size).dom().contains(va) implies {
        ||| old.cpu_tlb.dom().contains(key) && tlb_of_size(old.cpu_tlb[key], size).dom().contains(va) && tlb_of_size(old.cpu_tlb[key], size)[va].addr == tlb_of_size(new.cpu_tlb[key], size)[va].addr
        ||| cpu_tlb_entry_present_in_current_table(new, key.0, key.1, size, va)
    } by {
        match size {
            PageSize::SZ4k => { assert(tlb.tlb_4k().dom().contains(va)); assert(tlb.tlb_4k().spec_index(va) == tlb.tlb_4k[va]); },
            PageSize::SZ2m => { assert(tlb.tlb_2m().dom().contains(va)); assert(tlb.tlb_2m().spec_index(va) == tlb.tlb_2m[va]); },
            PageSize::SZ1g => { assert(tlb.tlb_1g().dom().contains(va)); assert(tlb.tlb_1g().spec_index(va) == tlb.tlb_1g[va]); },
        }
    };
}

/// TLBs that, key by key, are kept, emptied, or hold only what their cpu may cache after the step keep or replace by present
/// leaves every translation.
pub proof fn cpu_tlbs_kept_emptied_or_cacheable_implies_entries_kept_or_present(old: KernelU, new: KernelU)
    requires
        forall|key: (CpuId, Pcid)| #![trigger new.cpu_tlb[key]] new.cpu_tlb.dom().contains(key) && key.1 != KERNEL_DEFAULT_PCID ==> {
            ||| old.cpu_tlb.dom().contains(key) && new.cpu_tlb[key] == old.cpu_tlb[key]
            ||| new.cpu_tlb[key].is_empty()
            ||| cpu_tlb_subset_of_cacheable_u(new, key.0, key.1, new.cpu_tlb[key])
        },
    ensures cpu_tlb_entries_kept_or_present(old, new),
{
    assert forall|key: (CpuId, Pcid)| #![trigger new.cpu_tlb[key]] index_valid(NUM_CPUS, key.0) && key.1 != KERNEL_DEFAULT_PCID && new.cpu_tlb.dom().contains(key)
        implies cpu_tlb_key_kept_or_present(old, new, key) by {
        if old.cpu_tlb.dom().contains(key) && new.cpu_tlb[key] == old.cpu_tlb[key] { cpu_tlb_unchanged_implies_key_kept_or_present(old, new, key); }
        else if new.cpu_tlb[key].is_empty() { cpu_tlb_emptied_implies_key_kept_or_present(old, new, key); }
        else { cpu_tlb_cacheable_implies_key_kept_or_present(old, new, key); }
    };
}

/// A step whose TLB entries are kept or present and which keeps the container of every valid cpu gives the CPU TLB step
/// facts, for a domain `s` that gains no container.
pub proof fn cpu_owners_kept_implies_cpu_tlb_step_facts(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires cpu_tlb_entries_kept_or_present(old, new), cpu_owners_kept(old, new), iotlb_step_facts(old, new, l, d, s), kernel_u_ownership_wf(old),
    ensures cpu_tlb_step_facts(old, new, s),
{
    if new.ctn_mp.dom().contains(s) {
        assert forall|c: CpuId| #![trigger in_domain(new, s, new.cpu_arr[c as int].owning_ctn)] index_valid(NUM_CPUS, c) && in_domain(new, s, new.cpu_arr[c as int].owning_ctn)
            implies in_domain(old, s, old.cpu_arr[c as int].owning_ctn) || old.cpu_arr[c as int].state is Off by {
            reveal(kernel_u_cpu_ownership_wf);
            assert(new.cpu_arr[c as int].owning_ctn == old.cpu_arr[c as int].owning_ctn);
            assert(old.ctn_mp.dom().contains(old.cpu_arr[c as int].owning_ctn));
        };
    }
}

/// A step whose TLB entries are kept or present and which moves only Off cpus to another container gives the CPU TLB step facts,
/// for a domain `s` that gains no container.
pub proof fn cpu_owners_kept_or_off_implies_cpu_tlb_step_facts(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires
        cpu_tlb_entries_kept_or_present(old, new), iotlb_step_facts(old, new, l, d, s), kernel_u_ownership_wf(old),
        forall|c: CpuId| #![trigger new.cpu_arr[c as int]] index_valid(NUM_CPUS, c) ==> new.cpu_arr[c as int].owning_ctn == old.cpu_arr[c as int].owning_ctn || old.cpu_arr[c as int].state is Off,
    ensures cpu_tlb_step_facts(old, new, s),
{
    if new.ctn_mp.dom().contains(s) {
        assert forall|c: CpuId| #![trigger in_domain(new, s, new.cpu_arr[c as int].owning_ctn)] index_valid(NUM_CPUS, c) && in_domain(new, s, new.cpu_arr[c as int].owning_ctn)
            implies in_domain(old, s, old.cpu_arr[c as int].owning_ctn) || old.cpu_arr[c as int].state is Off by {
            reveal(kernel_u_cpu_ownership_wf);
            assert(new.cpu_arr[c as int].owning_ctn == old.cpu_arr[c as int].owning_ctn || old.cpu_arr[c as int].state is Off);
            assert(old.ctn_mp.dom().contains(old.cpu_arr[c as int].owning_ctn));
        };
    }
}

/// A step that keeps every TLB and the container of every valid cpu gives the CPU TLB step facts, for a domain `s` that gains no
/// container.
pub proof fn cpu_tlbs_and_owners_kept_implies_cpu_tlb_step_facts(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires new.cpu_tlb == old.cpu_tlb, cpu_owners_kept(old, new), iotlb_step_facts(old, new, l, d, s), kernel_u_ownership_wf(old),
    ensures cpu_tlb_step_facts(old, new, s),
{
    cpu_tlbs_kept_implies_entries_kept_or_present(old, new);
    cpu_owners_kept_implies_cpu_tlb_step_facts(old, new, l, d, s);
}

/// A byte that a frame of the page table of a process of `root` maps is a byte `root` maps.
pub proof fn table_leaf_byte_implies_domain_maps_byte(u: KernelU, root: RwLockContainerPtr, p: RwLockProcessPtr, size: PageSize, va: VAddr, a: PAddr)
    requires
        u.prc_mp.dom().contains(p), in_domain(u, root, u.prc_mp[p].owning_ctn), u.prc_mp[p].pt is Some, table_of_size(u.prc_mp[p].pt->Some_0, size).dom().contains(va),
        table_of_size(u.prc_mp[p].pt->Some_0, size)[va].addr <= a < table_of_size(u.prc_mp[p].pt->Some_0, size)[va].addr + page_size_bytes(size),
    ensures domain_maps_byte(u, root, a),
{
    let v = memory_view(u, root);
    match size {
        PageSize::SZ4k => { assert(v.pt_4k[(p, va)] == u.prc_mp[p].pt->Some_0.mapping_4k[va].addr); },
        PageSize::SZ2m => { assert(v.pt_2m[(p, va)] == u.prc_mp[p].pt->Some_0.mapping_2m[va].addr); },
        PageSize::SZ1g => { assert(v.pt_1g[(p, va)] == u.prc_mp[p].pt->Some_0.mapping_1g[va].addr); },
    }
}

/// A step with the IOTLB and CPU TLB step facts for the domain `s` that takes it keeps the CPU TLB invariant from `x` toward `y`,
/// when `x` and `y` are isolated after it, a domain that does not take it keeps its view, an Off cpu shows nothing before it,
/// and a 4K share from outside `y` into `y` copies a frame no translation of a cpu of `x` names.
pub proof fn step_facts_implies_cpu_translations_outside(old: KernelU, new: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr, x: RwLockContainerPtr,
    y: RwLockContainerPtr)
    requires
        cpu_tlb_step_facts(old, new, s), iotlb_step_facts(old, new, l, d, s), kernel_u_ownership_wf(old), kernel_u_ownership_wf(new), kernel_u_off_cpu_tlb_empty_wf(old),
        isolated(old, x, y), isolated(new, x, y), cpu_translations_outside(old, x, y),
        s != x ==> domain_view(new, x) =~~= domain_view(old, x),
        s != y ==> domain_view(new, y) =~~= domain_view(old, y),
        s == y && l is Share4kLeaf ==> share_4k_frame_outside_cpu_tlbs(old, d, y, x),
    ensures cpu_translations_outside(new, x, y),
{
    assert forall|c: CpuId, pcid: Pcid, size: PageSize, va: VAddr, a: PAddr| #![trigger cpu_tlb_entry_covers(new, c, pcid, size, va, a), domain_maps_byte(new, y, a)]
        in_domain(new, x, new.cpu_arr[c as int].owning_ctn) && cpu_tlb_entry_covers(new, c, pcid, size, va, a) implies !domain_maps_byte(new, y, a) by {
        let tlbn = tlb_of_size(new.cpu_tlb[(c, pcid)], size);
        assert(new.cpu_tlb[(c, pcid)] == new.cpu_tlb[(c, pcid)]);
        assert(tlbn.dom().contains(va));
        if cpu_tlb_entry_present_in_current_table(new, c, pcid, size, va) {
            reveal(kernel_u_cpu_ownership_wf);
            let p = new.cpu_arr[c as int].current_prc->Some_0;
            assert(new.prc_mp[p].owning_ctn == new.cpu_arr[c as int].owning_ctn);
            table_leaf_byte_implies_domain_maps_byte(new, x, p, size, va, a);
            kernel_u_io_leaf_wf_implies_leaf_addr_aligned_wf(new);
            memory_iso_implies_no_shared_byte(new, x, y, a);
        } else {
            let tlbo = tlb_of_size(old.cpu_tlb[(c, pcid)], size);
            assert(old.cpu_tlb.dom().contains((c, pcid)) && tlbo.dom().contains(va) && tlbo[va].addr == tlbn[va].addr);
            assert(cpu_tlb_entry_covers(old, c, pcid, size, va, a));
            if s == x {
                assert(in_domain(new, x, new.cpu_arr[c as int].owning_ctn));
                if old.cpu_arr[c as int].state is Off {
                    reveal(kernel_u_off_cpu_tlb_empty_wf);
                    tlb_of_size_is_single_tlb_entries_of_size(old.cpu_tlb[(c, pcid)], size);
                    assert(single_tlb_entries_of_size(old.cpu_tlb[(c, pcid)], size).dom().contains(va));
                }
            } else { assert(domain_view(new, x).cpus[c as int] == domain_view(old, x).cpus[c as int]); }
            assert(in_domain(old, x, old.cpu_arr[c as int].owning_ctn));
            assert(!domain_maps_byte(old, y, a));
            if domain_maps_byte(new, y, a) {
                if s == y {
                    if share_4k_copied_byte_from_outside(old, l, d, y, a) {
                        let f = share_4k_shared_frame(old, d);
                        assert(old.cpu_tlb[(c, pcid)] == old.cpu_tlb[(c, pcid)]);
                        assert(!(tlbo[va].addr < f + 0x1000 && f < tlbo[va].addr + page_size_bytes(size)));
                    } else {
                        assert(cpu_tlbs_outside_domain_free_byte(old, y, a));
                        if in_domain(old, y, old.cpu_arr[c as int].owning_ctn) { isolated_container_in_both_implies_false(old, x, y, old.cpu_arr[c as int].owning_ctn); }
                        assert(!cpu_tlb_entry_covers(old, c, pcid, size, va, a));
                    }
                } else {
                    domain_view_eq_implies_memory_view_eq(old, new, y);
                    assert(domain_maps_byte(old, y, a));
                }
            }
        }
    };
}
} // verus!
