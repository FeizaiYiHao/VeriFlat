//! The CPU TLB step facts of the steps that change a TLB or move a cpu, and the freshness of the frames an mmap or BAR map
//! installs against the translations cpus show.
use vstd::prelude::*;
use crate::*;
use crate::ni::*;
use crate::iotlb::*;
use crate::iotlb_steps::*;
use crate::cpu_tlb::*;
use veriflat_noninterference::{in_domain, steps_in_domain};
use veriflat_noninterference::ni_pci_bar::*;
use veriflat_map_4k::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::*;
use veriflat_syscall_kill_process::{syscall_kill_container::syscall_kill_container_spec::*, syscall_kill_process::syscall_kill_process_spec::*};
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use veriflat_syscall_pci_bar::syscall_pci_bar::syscall_pci_bar_spec::*;

verus! {
/// A byte of a frame that `kernel_u_no_usable_translation_overlaps_frame` keeps free is named by no translation a valid cpu
/// shows under a non-default PCID.
pub proof fn no_usable_translation_overlaps_frame_implies_cpu_tlbs_free_byte(u: KernelU, root: RwLockContainerPtr, size: PageSize, frame: PAddr, a: PAddr)
    requires kernel_u_no_usable_translation_overlaps_frame(u, size, frame), kernel_u_cpu_tlb_keys_valid_wf(u), frame <= a < frame + page_size_bytes(size),
    ensures cpu_tlbs_outside_domain_free_byte(u, root, a),
{
    reveal(kernel_u_cpu_tlb_keys_valid_wf);
    assert forall|c: CpuId, pcid: Pcid, sz: PageSize, va: VAddr| #![trigger cpu_tlb_entry_covers(u, c, pcid, sz, va, a)]
        !in_domain(u, root, u.cpu_arr[c as int].owning_ctn) implies !cpu_tlb_entry_covers(u, c, pcid, sz, va, a) by {
        if cpu_tlb_entry_covers(u, c, pcid, sz, va, a) {
            assert(pcid_valid(pcid));
            match sz {
                PageSize::SZ4k => { assert(u.cpu_tlb[(c, pcid)].tlb_4k.dom().contains(va)); assert(u.cpu_tlb[(c, pcid)].tlb_4k[va] == u.cpu_tlb[(c, pcid)].tlb_4k[va]); },
                PageSize::SZ2m => { assert(u.cpu_tlb[(c, pcid)].tlb_2m.dom().contains(va)); assert(u.cpu_tlb[(c, pcid)].tlb_2m[va] == u.cpu_tlb[(c, pcid)].tlb_2m[va]); },
                PageSize::SZ1g => { assert(u.cpu_tlb[(c, pcid)].tlb_1g.dom().contains(va)); assert(u.cpu_tlb[(c, pcid)].tlb_1g[va] == u.cpu_tlb[(c, pcid)].tlb_1g[va]); },
            }
        }
    };
}

/// A byte of a BAR 4K page or of a 2M BAR chunk of slot `slot`, whose function the process `p` that cpu `d` of `s` runs holds,
/// is named by no translation that a valid cpu outside `s` shows under a non-default PCID: such a translation would name a BAR
/// page of a function owned by a process of that cpu's container.
pub proof fn bar_byte_of_owned_function_implies_cpu_tlbs_free_byte(u: KernelU, d: CpuId, p: RwLockProcessPtr, s: RwLockContainerPtr, slot: usize, index: usize, huge: bool,
    a: PAddr)
    requires
        kernel_u_ownership_wf(u), kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf(u), steps_in_domain(u, d, s), u.cpu_arr[d as int].current_prc == Some(p),
        slot < u.pci_bars.len(), u.prc_mp[p].pt->Some_0.pci_functions.dom().contains(u.pci_bars[slot as int].bdf),
        !huge ==> u.pci_bars[slot as int].spec_page_4k(index) is Some && map_pci_bar_4k_page(u, slot, index) <= a < map_pci_bar_4k_page(u, slot, index) + 0x1000,
        huge ==> u.pci_bars[slot as int].spec_page_2m(index) is Some && map_pci_bar_2m_page(u, slot, index) <= a < map_pci_bar_2m_page(u, slot, index) + 0x200000,
    ensures cpu_tlbs_outside_domain_free_byte(u, s, a),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_pci_ownership_wf); reveal(kernel_u_io_leaf_wf); reveal(kernel_u_cpu_tlb_bar_owner_in_cpu_container_wf);
    let bdf = u.pci_bars[slot as int].bdf;
    assert(u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some);
    assert(u.iommu_root_table.owners[bdf.0 as int][bdf.1 as int][bdf.2 as int] == Some(p));
    let q: PAddr = if huge {
        let f = map_pci_bar_2m_page(u, slot, index);
        bar_slot_chunk_page_implies_function_of_page(u.pci_bars, slot, index, f);
        let q = (f + (a - f) / 0x1000 * 0x1000) as PAddr;
        assert(q % 0x1000 == 0 && f <= q <= a < q + 0x1000 && q < f + 0x200000) by (nonlinear_arith) requires f % 0x200000 == 0, f <= a < f + 0x200000, q == f + (a - f) / 0x1000 * 0x1000;
        bar_slot_chunk_page_implies_function_of_page(u.pci_bars, slot, index, q);
        q
    } else {
        bar_slot_page_implies_function_of_page(u.pci_bars, slot, index);
        map_pci_bar_4k_page(u, slot, index)
    };
    assert(pci_bar_page(u.pci_bars, q) && pci_bar_function_of_page(u.pci_bars, q) == Some(bdf) && q <= a < q + 0x1000);
    assert forall|c: CpuId, pcid: Pcid, sz: PageSize, va: VAddr| #![trigger cpu_tlb_entry_covers(u, c, pcid, sz, va, a)]
        !in_domain(u, s, u.cpu_arr[c as int].owning_ctn) implies !cpu_tlb_entry_covers(u, c, pcid, sz, va, a) by {
        if cpu_tlb_entry_covers(u, c, pcid, sz, va, a) {
            tlb_of_size_is_single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], sz);
            let e = single_tlb_entries_of_size(u.cpu_tlb[(c, pcid)], sz)[va];
            assert(e.addr <= a < e.addr + page_size_bytes(sz));
            assert(q < e.addr + page_size_byte_count(sz) && e.addr < q + 0x1000);
            assert(u.prc_mp[p].owning_ctn == u.cpu_arr[d as int].owning_ctn);
        }
    };
}

/// A TLB flush of `pcid` from `pre` keeps or replaces by present leaves every translation of a state `old` with the TLBs of
/// `pre`, and keeps the cpus.
pub proof fn cpu_tlb_pcid_flushed_implies_entries_kept_or_present(old: KernelU, pre: KernelU, new: KernelU, pcid: Pcid, ctn: Option<RwLockContainerPtr>)
    requires kernel_u_cpu_tlb_pcid_flushed(pre, new, pcid, ctn), old.cpu_tlb == pre.cpu_tlb,
    ensures cpu_tlb_entries_kept_or_present(old, new), new.cpu_arr == pre.cpu_arr,
{
    reveal(kernel_u_cpu_tlb_pcid_flushed);
    let changed = new.cpu_tlb.dom().filter(|key: (CpuId, Pcid)| !pre.cpu_tlb.dom().contains(key) || pre.cpu_tlb[key] != new.cpu_tlb[key]);
    assert forall|key: (CpuId, Pcid)| #![trigger new.cpu_tlb[key]] new.cpu_tlb.dom().contains(key) && key.1 != KERNEL_DEFAULT_PCID implies {
        ||| old.cpu_tlb.dom().contains(key) && new.cpu_tlb[key] == old.cpu_tlb[key]
        ||| new.cpu_tlb[key].is_empty()
        ||| cpu_tlb_subset_of_cacheable_u(new, key.0, key.1, new.cpu_tlb[key])
    } by { if !(pre.cpu_tlb.dom().contains(key) && pre.cpu_tlb[key] == new.cpu_tlb[key]) { assert(changed.contains(key)); } };
    cpu_tlbs_kept_emptied_or_cacheable_implies_entries_kept_or_present(old, new);
}

/// A TLB flush step of the process of the thread on cpu `d` gives the CPU TLB step facts.
pub proof fn current_process_tlb_flush_step_implies_cpu_tlb_step_facts(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires current_process_tlb_flush_step(u, u2, d), iotlb_step_facts(u, u2, l, d, s), kernel_u_ownership_wf(u),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(current_process_tlb_flush_step);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let container = u.ctn_mp[thread.owning_ctn];
    let locked = KernelU { ctn_mp: u.ctn_mp.insert(thread.owning_ctn, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(d), ..container }), ..u };
    if u2 == locked { cpu_tlbs_kept_implies_entries_kept_or_present(u, u2); }
    else { cpu_tlb_pcid_flushed_implies_entries_kept_or_present(u, locked, u2, u.prc_mp[thread.owning_prc].pcid, Some(thread.owning_ctn)); }
    ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
}

/// A TLB flush step of the caller's process gives the CPU TLB step facts.
pub proof fn caller_process_tlb_flush_step_implies_cpu_tlb_step_facts(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires caller_process_tlb_flush_step(u, u2, d), iotlb_step_facts(u, u2, l, d, s), kernel_u_ownership_wf(u),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(caller_process_tlb_flush_step);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let container = u.ctn_mp[thread.owning_ctn];
    let locked = KernelU { ctn_mp: u.ctn_mp.insert(thread.owning_ctn, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(d), ..container }), ..u };
    if u2 == locked { cpu_tlbs_kept_implies_entries_kept_or_present(u, u2); }
    else { cpu_tlb_pcid_flushed_implies_entries_kept_or_present(u, locked, u2, u.prc_mp[u.thrd_mp[thread.caller->Some_0].owning_prc].pcid, Some(thread.owning_ctn)); }
    ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
}

/// A per-address flush of the keys `u2` changes from a state with the TLBs of `u`, each a valid key, keeps or replaces by present
/// leaves every translation.
pub proof fn cpu_tlb_va_flushed_keys_implies_entries_kept_or_present(u: KernelU, locked: KernelU, u2: KernelU, pcid: Pcid, start_va: VAddr, len: usize, stride_2m: bool,
    ctn: RwLockContainerPtr)
    requires
        locked.cpu_tlb == u.cpu_tlb, kernel_u_cpu_tlb_keys_valid_wf(u),
        forall|key: (CpuId, Pcid)| #![trigger u2.cpu_tlb.dom().contains(key)]
            u2.cpu_tlb.dom().contains(key) && !(locked.cpu_tlb.dom().contains(key) && locked.cpu_tlb[key] == u2.cpu_tlb[key])
                ==> key.1 == pcid && kernel_u_cpu_tlb_va_flushed(locked, u2, key.0, pcid, start_va, len, stride_2m, ctn),
    ensures cpu_tlb_entries_kept_or_present(u, u2),
{
    assert forall|key: (CpuId, Pcid)| #![trigger u2.cpu_tlb[key]] index_valid(NUM_CPUS, key.0) && key.1 != KERNEL_DEFAULT_PCID && u2.cpu_tlb.dom().contains(key)
        implies cpu_tlb_key_kept_or_present(u, u2, key) by {
        if u.cpu_tlb.dom().contains(key) && u.cpu_tlb[key] == u2.cpu_tlb[key] { cpu_tlb_unchanged_implies_key_kept_or_present(u, u2, key); } else {
            assert(u2.cpu_tlb.dom().contains(key));
            reveal(kernel_u_cpu_tlb_va_flushed); reveal(kernel_u_cpu_tlb_keys_valid_wf);
            assert(key == (key.0, pcid));
            assert(u.cpu_tlb.dom().contains(key));
            cpu_tlb_va_range_flushed_implies_key_kept_or_present(u, u2, key, start_va, len, stride_2m);
        }
    };
}

/// A per-address TLB flush step of the process of the thread on cpu `d` gives the CPU TLB step facts.
pub proof fn current_process_tlb_va_flush_step_implies_cpu_tlb_step_facts(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr, start_va: VAddr, len: usize,
    stride_2m: bool)
    requires current_process_tlb_va_flush_step(u, u2, d, start_va, len, stride_2m), iotlb_step_facts(u, u2, l, d, s), kernel_u_ownership_wf(u), kernel_u_cpu_tlb_keys_valid_wf(u),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(current_process_tlb_va_flush_step);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let container = u.ctn_mp[thread.owning_ctn];
    let locked = KernelU { ctn_mp: u.ctn_mp.insert(thread.owning_ctn, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(d), ..container }), ..u };
    if u2 == locked { cpu_tlbs_kept_implies_entries_kept_or_present(u, u2); }
    else { cpu_tlb_va_flushed_keys_implies_entries_kept_or_present(u, locked, u2, u.prc_mp[thread.owning_prc].pcid, start_va, len, stride_2m, thread.owning_ctn); }
    ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
}

/// A per-address TLB flush step of the caller's process gives the CPU TLB step facts.
pub proof fn caller_process_tlb_va_flush_step_implies_cpu_tlb_step_facts(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, s: RwLockContainerPtr, start_va: VAddr, len: usize,
    stride_2m: bool)
    requires caller_process_tlb_va_flush_step(u, u2, d, start_va, len, stride_2m), iotlb_step_facts(u, u2, l, d, s), kernel_u_ownership_wf(u), kernel_u_cpu_tlb_keys_valid_wf(u),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(caller_process_tlb_va_flush_step);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let container = u.ctn_mp[thread.owning_ctn];
    let locked = KernelU { ctn_mp: u.ctn_mp.insert(thread.owning_ctn, ContainerU { cpu_set_lock: container.cpu_set_lock.with_reader(d), ..container }), ..u };
    if u2 == locked { cpu_tlbs_kept_implies_entries_kept_or_present(u, u2); }
    else {
        cpu_tlb_va_flushed_keys_implies_entries_kept_or_present(u, locked, u2, u.prc_mp[u.thrd_mp[thread.caller->Some_0].owning_prc].pcid, start_va, len, stride_2m, thread.owning_ctn);
    }
    ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
}

/// TLBs that are `tlbs` except keys of one cpu dropped to empty, where every non-default key of `tlbs` is the old one or holds only
/// what its cpu may cache after the step, keep or replace by present leaves every translation.
pub proof fn cpu_tlbs_noncurrent_dropped_implies_entries_kept_or_present(old: KernelU, new: KernelU, tlbs: Map<(CpuId, Pcid), SingleTLB>, cpu: CpuId)
    requires
        exists|pcid: Pcid| kernel_u_cpu_tlbs_noncurrent_dropped(new, tlbs, cpu, pcid),
        forall|key: (CpuId, Pcid)| #![trigger tlbs[key]] tlbs.dom().contains(key) && key.1 != KERNEL_DEFAULT_PCID
            ==> (old.cpu_tlb.dom().contains(key) && tlbs[key] == old.cpu_tlb[key]) || cpu_tlb_subset_of_cacheable_u(new, key.0, key.1, tlbs[key]),
    ensures cpu_tlb_entries_kept_or_present(old, new),
{
    assert forall|key: (CpuId, Pcid)| #![trigger new.cpu_tlb[key]] new.cpu_tlb.dom().contains(key) && key.1 != KERNEL_DEFAULT_PCID implies {
        ||| old.cpu_tlb.dom().contains(key) && new.cpu_tlb[key] == old.cpu_tlb[key]
        ||| new.cpu_tlb[key].is_empty()
        ||| cpu_tlb_subset_of_cacheable_u(new, key.0, key.1, new.cpu_tlb[key])
    } by {
        let pcid = choose|pcid: Pcid| kernel_u_cpu_tlbs_noncurrent_dropped(new, tlbs, cpu, pcid);
        assert(tlbs.dom().contains(key)); assert(tlbs[key] == tlbs[key]);
    };
    cpu_tlbs_kept_emptied_or_cacheable_implies_entries_kept_or_present(old, new);
}

/// A switch-like step whose TLBs are the old ones, with the PCID `flushed` of cpu `cpu` replaced by what it may cache when given,
/// except keys of that cpu dropped to empty, keeps or replaces by present leaves every translation.
pub proof fn cpu_tlbs_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(old: KernelU, new: KernelU, cpu: CpuId, flushed: Option<Pcid>,
    tlbs: Map<(CpuId, Pcid), SingleTLB>)
    requires
        tlbs == match flushed { Some(p) => old.cpu_tlb.insert((cpu, p), new.cpu_tlb[(cpu, p)]), None => old.cpu_tlb },
        exists|pcid: Pcid| kernel_u_cpu_tlbs_noncurrent_dropped(new, tlbs, cpu, pcid),
        flushed matches Some(p) ==> cpu_tlb_subset_of_cacheable_u(new, cpu, p, new.cpu_tlb[(cpu, p)]),
    ensures cpu_tlb_entries_kept_or_present(old, new),
{
    assert forall|key: (CpuId, Pcid)| #![trigger tlbs[key]] tlbs.dom().contains(key) && key.1 != KERNEL_DEFAULT_PCID
        implies (old.cpu_tlb.dom().contains(key) && tlbs[key] == old.cpu_tlb[key]) || cpu_tlb_subset_of_cacheable_u(new, key.0, key.1, tlbs[key]) by {
        if flushed is Some && key == (cpu, flushed->Some_0) {} else {}
    };
    cpu_tlbs_noncurrent_dropped_implies_entries_kept_or_present(old, new, tlbs, cpu);
}

/// A step that goes idle, keeping the old TLBs with the default PCID of cpu `cpu` emptied when `flushed_default` holds, except
/// keys of that cpu dropped to empty, keeps every translation it shows under a non-default PCID.
pub proof fn cpu_tlbs_default_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(old: KernelU, new: KernelU, cpu: CpuId, flushed_default: bool)
    requires
        kernel_u_cpu_tlbs_noncurrent_dropped(new, if flushed_default {
            old.cpu_tlb.insert((cpu, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { old.cpu_tlb }, cpu, KERNEL_DEFAULT_PCID),
    ensures cpu_tlb_entries_kept_or_present(old, new),
{
    let tlbs = if flushed_default { old.cpu_tlb.insert((cpu, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() }) } else { old.cpu_tlb };
    assert forall|key: (CpuId, Pcid)| #![trigger tlbs[key]] tlbs.dom().contains(key) && key.1 != KERNEL_DEFAULT_PCID
        implies (old.cpu_tlb.dom().contains(key) && tlbs[key] == old.cpu_tlb[key]) || cpu_tlb_subset_of_cacheable_u(new, key.0, key.1, tlbs[key]) by {
        assert(key != (cpu, KERNEL_DEFAULT_PCID));
    };
    assert(kernel_u_cpu_tlbs_noncurrent_dropped(new, tlbs, cpu, KERNEL_DEFAULT_PCID));
    cpu_tlbs_noncurrent_dropped_implies_entries_kept_or_present(old, new, tlbs, cpu);
}

/// A cpu going off empties its TLB under every non-default PCID and keeps every other key.
pub proof fn cpu_went_off_implies_entries_kept_or_present(old: KernelU, new: KernelU, cpu: CpuId, flushed_default: bool)
    requires new.cpu_tlb == cpu_tlb_after_cpu_went_off(old.cpu_tlb, cpu, flushed_default),
    ensures cpu_tlb_entries_kept_or_present(old, new),
{
    let empty = SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() };
    let after_default = if flushed_default { old.cpu_tlb.insert((cpu, KERNEL_DEFAULT_PCID), empty) } else { old.cpu_tlb };
    assert forall|key: (CpuId, Pcid)| #![trigger new.cpu_tlb[key]] new.cpu_tlb.dom().contains(key) && key.1 != KERNEL_DEFAULT_PCID implies {
        ||| old.cpu_tlb.dom().contains(key) && new.cpu_tlb[key] == old.cpu_tlb[key]
        ||| new.cpu_tlb[key].is_empty()
        ||| cpu_tlb_subset_of_cacheable_u(new, key.0, key.1, new.cpu_tlb[key])
    } by {
        assert(after_default.dom().contains(key));
        assert(key != (cpu, KERNEL_DEFAULT_PCID));
        if key.0 == cpu { assert(new.cpu_tlb[key] == empty); assert(empty.tlb_4k().dom() =~= Set::<VAddr>::empty()); assert(empty.tlb_2m().dom() =~= Set::<VAddr>::empty()); assert(empty.tlb_1g().dom() =~= Set::<VAddr>::empty()); }
        else { assert(new.cpu_tlb[key] == after_default[key]); }
    };
    cpu_tlbs_kept_emptied_or_cacheable_implies_entries_kept_or_present(old, new);
}

/// A CPU TLB fill adds to the TLB of `(cpu_id, pcid)` only present leaves of the process the cpu runs, and changes nothing else.
pub proof fn cpu_tlb_filled_implies_cpu_tlb_step_facts(u: KernelU, u2: KernelU, cpu_id: CpuId, pcid: Pcid, added: SingleTLB, l: StepLabel, d: CpuId, s: RwLockContainerPtr)
    requires kernel_u_cpu_tlb_filled_step(u, u2, cpu_id, pcid, added), iotlb_step_facts(u, u2, l, d, s), kernel_u_ownership_wf(u), kernel_u_cpu_tlb_keys_valid_wf(u),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(kernel_u_cpu_tlb_filled_step); reveal(kernel_u_cpu_tlb_keys_valid_wf);
    let key0 = (cpu_id, pcid);
    assert(u.cpu_tlb.dom().contains(key0));
    assert(added.tlb_4k() == added.tlb_4k && added.tlb_2m() == added.tlb_2m && added.tlb_1g() == added.tlb_1g);
    assert forall|key: (CpuId, Pcid)| #![trigger u2.cpu_tlb[key]] index_valid(NUM_CPUS, key.0) && key.1 != KERNEL_DEFAULT_PCID && u2.cpu_tlb.dom().contains(key)
        implies cpu_tlb_key_kept_or_present(u, u2, key) by {
        if key == key0 {
            assert forall|size: PageSize, va: VAddr| #![trigger tlb_of_size(u2.cpu_tlb[key], size).dom().contains(va)] tlb_of_size(u2.cpu_tlb[key], size).dom().contains(va) implies {
                ||| u.cpu_tlb.dom().contains(key) && tlb_of_size(u.cpu_tlb[key], size).dom().contains(va) && tlb_of_size(u.cpu_tlb[key], size)[va].addr == tlb_of_size(u2.cpu_tlb[key], size)[va].addr
                ||| cpu_tlb_entry_present_in_current_table(u2, key.0, key.1, size, va)
            } by {
                if tlb_of_size(added, size).dom().contains(va) {
                    match size {
                        PageSize::SZ4k => { assert(added.tlb_4k().dom().contains(va)); },
                        PageSize::SZ2m => { assert(added.tlb_2m().dom().contains(va)); },
                        PageSize::SZ1g => { assert(added.tlb_1g().dom().contains(va)); },
                    }
                }
            };
        } else { cpu_tlb_unchanged_implies_key_kept_or_present(u, u2, key); }
    };
    ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
}

/// An IPC rendezvous keeps every TLB and moves at most an Off cpu.
pub proof fn ipc_rendezvous_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is IpcRendezvous, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(ipc_rendezvous_step_pre); reveal(ipc_rendezvous_step); reveal(kernel_u_ipc_rendezvous_changed); cpu_ownership_wf_implies_current_objects_live(u, d);
    let (edp_idx, waiting_state, payload) = (l->IpcRendezvous_channel_index, l->IpcRendezvous_waiting_state, l->IpcRendezvous_payload);
    let result = ipc_rendezvous_result(u, d, edp_idx, waiting_state, payload);
    let transfer = ipc_cpu_transfer(u, d, edp_idx, payload, result);
    cpu_tlbs_kept_implies_entries_kept_or_present(u, u2);
    if u2.ctn_mp.dom().contains(s) {
        assert forall|c: CpuId| #![trigger in_domain(u2, s, u2.cpu_arr[c as int].owning_ctn)] index_valid(NUM_CPUS, c) && in_domain(u2, s, u2.cpu_arr[c as int].owning_ctn)
            implies in_domain(u, s, u.cpu_arr[c as int].owning_ctn) || u.cpu_arr[c as int].state is Off by {
            reveal(kernel_u_cpu_ownership_wf);
            if transfer is Some && c == transfer->Some_0.0 { assert(u.cpu_arr[c as int].state is Off); } else {
                assert(u2.cpu_arr[c as int].owning_ctn == u.cpu_arr[c as int].owning_ctn);
                assert(u.ctn_mp.dom().contains(u.cpu_arr[c as int].owning_ctn));
            }
        };
    }
}

/// Moving a cpu of a killed container to the killer's container keeps every TLB and moves a cpu inside the killer's domain.
pub proof fn kill_container_move_cpu_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillContainerMoveCpu, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(kill_container_middle_step_pre); reveal(kill_container_move_cpu_step);
    let target = kill_container_target(u, d);
    let owner = u.cpu_arr[d as int].owning_ctn;
    assert(in_domain(u, s, target)) by {
        reveal(kernel_u_container_tree_wf);
        if target != owner {
            if owner != s { assert(u.ctn_mp[owner].uppertree_seq.contains(s)); }
            assert(u.ctn_mp[target].uppertree_seq.contains(s));
        }
    };
    let moved = Set::range(0usize, NUM_CPUS).filter(|i: CpuId| u.cpu_arr[i as int] != u2.cpu_arr[i as int]);
    cpu_tlbs_kept_implies_entries_kept_or_present(u, u2);
    if u2.ctn_mp.dom().contains(s) {
        assert forall|c: CpuId| #![trigger in_domain(u2, s, u2.cpu_arr[c as int].owning_ctn)] index_valid(NUM_CPUS, c) && in_domain(u2, s, u2.cpu_arr[c as int].owning_ctn)
            implies in_domain(u, s, u.cpu_arr[c as int].owning_ctn) || u.cpu_arr[c as int].state is Off by {
            reveal(kernel_u_cpu_ownership_wf);
            if u.cpu_arr[c as int] != u2.cpu_arr[c as int] { assert(moved.contains(c)); } else { assert(u.ctn_mp.dom().contains(u.cpu_arr[c as int].owning_ctn)); }
        };
    }
}

/// A thread exit's last step sends the cpu idle, keeping every TLB except keys of that cpu dropped to empty, and keeps every
/// cpu's container.
pub proof fn thread_exit_finish_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ThreadExitFinish, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(thread_exit_exit_step_pre); reveal(thread_exit_exit_step); reveal(kernel_u_thread_exit_changed);
    crate::pcid::thread_exit_finish_held_state(u, u2, d);
    let empty = SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() };
    assert(kernel_u_cpu_tlbs_noncurrent_dropped(u2, u.cpu_tlb, d, KERNEL_DEFAULT_PCID) || kernel_u_cpu_tlbs_noncurrent_dropped(u2, u.cpu_tlb.insert((d, KERNEL_DEFAULT_PCID), empty), d, KERNEL_DEFAULT_PCID));
    if kernel_u_cpu_tlbs_noncurrent_dropped(u2, u.cpu_tlb, d, KERNEL_DEFAULT_PCID) { cpu_tlbs_default_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(u, u2, d, false); }
    else { cpu_tlbs_default_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(u, u2, d, true); }
    ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
}

/// A refused exit sends the cpu idle, keeping every TLB except keys of that cpu dropped to empty, and keeps every cpu's
/// container.
pub proof fn thread_exit_zombie_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is ThreadExitZombie, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(thread_exit_zombify_step_pre); reveal(thread_exit_zombify_step);
    if kernel_u_cpu_tlbs_noncurrent_dropped(u2, u.cpu_tlb, d, KERNEL_DEFAULT_PCID) { cpu_tlbs_default_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(u, u2, d, false); }
    else { cpu_tlbs_default_flushed_and_noncurrent_dropped_implies_entries_kept_or_present(u, u2, d, true); }
    ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
}

/// Forcing the cpu running the kill victim to idle keeps every TLB except keys of that cpu dropped to empty, and keeps every
/// cpu's container.
pub proof fn kill_process_cpu_to_idle_implies_cpu_tlb_step_facts(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, s: RwLockContainerPtr)
    requires l is KillProcessCpuToIdle, labeled_step(l, u, u2, d), iotlb_step_pre(u, d, s), kernel_u_ownership_wf(u2), steps_in_domain(u, d, s), iotlb_step_facts(u, u2, l, d, s),
    ensures cpu_tlb_step_facts(u, u2, s),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_kill_running_victim_step);
    let remote = u.thrd_mp[kill_process_stage(u, d)->Thread_thrd_ptr].state->RUNNING_cpu_id;
    cpu_tlbs_noncurrent_dropped_implies_entries_kept_or_present(u, u2, u.cpu_tlb, remote);
    ownership_wf_implies_cpu_arr_len(u); cpu_owners_kept_implies_cpu_tlb_step_facts(u, u2, l, d, s);
}
} // verus!
