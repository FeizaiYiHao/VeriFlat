//! ACPI.

use core::ptr;
use core::mem;

use acpi::{AcpiTables, AcpiTable, PhysicalMapping};
use acpi::handler::AcpiHandler;
use acpi::madt::{Madt, MadtEntry};
use acpi::mcfg::Mcfg;
use acpi::sdt::{Signature, SdtHeader};
use astd::boot::{MAX_CPUS, MAX_IOMMU_UNITS};
use astd::heapless::Vec as ArrayVec;

#[derive(Clone, Debug)]
struct NullAcpiHandler {}

#[derive(Debug)]
#[repr(C, packed)]
struct Dmar {
    header: SdtHeader,

    host_address_width: u8,
    flags: u8,
    _reserved: [u8; 10],
}

#[derive(Debug, Clone, Copy)]
#[repr(C, packed)]
struct RemappingHeader {
    struct_type: u16,
    length: u16,
}

#[derive(Debug)]
struct RemappingPtrIter {
    cur: *const u8,
    limit: *const u8,
}

/// DMA Remapping Hardware Unit Definition
///
/// Section 8.3
#[derive(Debug)]
#[repr(C, packed)]
struct Drhd {
    header: RemappingHeader,
    flags: u8,
    size: u8,
    segment_number: u16,
    register_base_address: u64,
}

impl NullAcpiHandler {
    fn new() -> Self {
        Self {}
    }
}

impl AcpiHandler for NullAcpiHandler {
    unsafe fn map_physical_region<T>(&self, physical_address: usize, size: usize) -> PhysicalMapping<Self, T> {
        let p = ptr::NonNull::new_unchecked(physical_address as *mut T);
        PhysicalMapping::new(
            physical_address,
            p,
            size,
            size,
            self.clone(),
        )
    }

    fn unmap_physical_region<T>(_region: &PhysicalMapping<Self, T>) {
        // no-op
    }
}

impl Dmar {
    fn iter_remapping_structs(&self) -> RemappingPtrIter {
        let entries_length = self.header.length as usize - mem::size_of::<Self>();
        let start = unsafe {
            (self as *const Self).add(1) as *const u8
        };
        let limit = unsafe {
            start.add(entries_length)
        };
        RemappingPtrIter {
            cur: start,
            limit,
        }
    }
}

unsafe impl AcpiTable for Dmar {
    const SIGNATURE: Signature = Signature::DMAR;

    fn header(&self) -> &SdtHeader {
        &self.header
    }
}

impl Iterator for RemappingPtrIter {
    type Item = &'static RemappingHeader;

    fn next(&mut self) -> Option<Self::Item> {
        if self.cur >= self.limit {
            return None;
        }

        let header = unsafe {
            &*(self.cur as *const RemappingHeader)
        };
        self.cur = unsafe {
            self.cur.add(header.length as usize)
        };

        log::info!("Header: {:?}", header);

        Some(header)
    }
}

impl Drhd {
    /// Flag INCLUDE_PCI_ALL (VT-d 8.3): the unit's scope is every PCI function of its segment that no other unit's device
    /// scope lists.
    const INCLUDE_PCI_ALL: u8 = 1 << 0;
    /// Device-scope entry types (VT-d 8.3.1): a PCI endpoint function, a PCI-to-PCI bridge with everything below it, and
    /// an I/O APIC (its enumeration ID is the I/O APIC ID of the MADT). The other types (HPET, ACPI namespace device) name
    /// no PCI function.
    const SCOPE_PCI_ENDPOINT: u8 = 1;
    const SCOPE_PCI_SUB_HIERARCHY: u8 = 2;
    const SCOPE_IOAPIC: u8 = 3;

    /// The device-scope entries that follow the fixed part, as `(type, enumeration ID, start bus, path)`; the path holds
    /// one `(device, function)` byte pair per level.
    fn scope_entries(&self) -> impl Iterator<Item = (u8, u8, u8, &[u8])> + '_ {
        let base = self as *const Self as *const u8;
        let end = self.header.length as usize;
        let mut offset = mem::size_of::<Self>();
        core::iter::from_fn(move || {
            if offset >= end {
                return None;
            }
            let entry = unsafe { core::slice::from_raw_parts(base.add(offset), end - offset) };
            let length = *entry.get(1).unwrap_or(&0) as usize;
            assert!(length >= 6 && length % 2 == 0 && length <= entry.len(), "DMAR device-scope entry of length {} at offset {} of a DRHD of length {}", length, offset, end);
            offset += length;
            Some((entry[0], entry[4], entry[5], &entry[6..length]))
        })
    }
}

/// What one device-scope entry covers: one PCI function, or every bus below a bridge (inclusive range).
#[derive(Clone, Copy, Debug)]
enum Scope {
    Function(u8, u8, u8),
    Buses(u8, u8),
}

/// The most PCI device-scope entries `probe_iommu` records (a bridge entry counts twice).
const MAX_DEVICE_SCOPES: usize = 512;

/// The function a device-scope path names (VT-d 8.3.1): the first `(device, function)` pair lies on `start_bus`, and
/// each later pair on the secondary bus of the bridge the pair before names. `None` when a bridge on the way is absent.
fn scope_target(start_bus: u8, path: &[u8]) -> Option<(u8, u8, u8)> {
    let mut bus = start_bus;
    let mut target = None;
    for pair in path.chunks_exact(2) {
        let (device, function) = (pair[0], pair[1]);
        assert!(device < 32 && function < 8, "DMAR device-scope path {:02x?} names device {} function {}", path, device, function);
        if let Some((bridge_bus, bridge_device, bridge_function)) = target {
            bus = crate::pci::bridge_buses(bridge_bus, bridge_device, bridge_function)?.0;
        }
        target = Some((bus, device, function));
    }
    target
}

impl RemappingHeader {
    const TYPE_DRHD: u16 = 0;

    fn as_drhd<'a>(&self) -> Option<&'a Drhd> {
        if self.struct_type != Self::TYPE_DRHD {
            return None;
        }

        let p = self as *const RemappingHeader as *const Drhd;
        let r = unsafe { &*p };
        Some(r)
    }
}

/// The ACPI tables, found from the RSDP that the bootloader passed (multiboot2 tags 14 and 15, which a UEFI
/// bootloader provides, or the PVH start info), else by searching the BIOS area, where a UEFI machine has none.
fn tables() -> AcpiTables<NullAcpiHandler> {
    let handler = NullAcpiHandler::new();
    unsafe {
        match crate::boot::get_rsdp_address() {
            Some(address) => AcpiTables::from_rsdp(handler, address).expect("invalid RSDP from the bootloader"),
            None => AcpiTables::search_for_rsdp_bios(handler).expect("failed to find RSDP"),
        }
    }
}

/// Local APIC IDs of the enabled processors listed in the MADT, in table order: Processor Local APIC (type 0) and
/// Processor Local x2APIC (type 9) entries alike, since firmware that hands over in x2APIC mode may list processors only
/// as type 9; an ID listed twice counts once. IDs above 254 are refused with a warning (the processor stays down):
/// the kernel takes 8-bit IDs and 255 is the xAPIC broadcast ID.
pub fn probe_cpus() -> ArrayVec<u8, MAX_CPUS> {
    let acpi = tables();
    let madt = acpi.find_table::<Madt>().expect("failed to find MADT");

    let mut ids: ArrayVec<u8, MAX_CPUS> = ArrayVec::new();
    let (mut type0, mut type9) = (0usize, 0usize);
    for entry in madt.get().entries() {
        let (apic_id, flags) = match entry {
            MadtEntry::LocalApic(lapic) => {
                type0 += 1;
                (lapic.apic_id as u32, lapic.flags)
            }
            MadtEntry::LocalX2Apic(x2apic) => {
                type9 += 1;
                (x2apic.x2apic_id, x2apic.flags)
            }
            _ => continue,
        };
        if flags & 1 == 0 {
            continue;
        }
        if apic_id > 254 {
            log::warn!("APIC ID {} is above 254, which VeriFlat does not support; that processor stays down", apic_id);
            continue;
        }
        if ids.iter().any(|&id| id as u32 == apic_id) {
            continue;
        }
        if ids.push(apic_id as u8).is_err() {
            log::warn!("more than {} processors; ignoring APIC ID {}", MAX_CPUS, apic_id);
        }
    }
    log::info!("MADT: {} local APIC and {} local x2APIC entries, {} enabled processors taken", type0, type9, ids.len());
    ids
}

/// Register bases of the VT-d remapping units, in DMAR order, and the DMAR host address width in bits (the
/// physical addresses DMA can reach). VeriFlat's isolation needs DMA remapping, so a machine without a DMAR table
/// or a DRHD entry does not boot. PCI segment groups other than 0 are not supported: the kernel's requester IDs
/// have no segment. A function outside every unit's device scope would reach memory and the interrupt address range
/// untranslated, so every function the PCI scan finds must lie in a unit's scope: under a unit with INCLUDE_PCI_ALL
/// (every function of segment 0 that no other unit lists), or named by a device-scope entry, itself or below a bridge
/// entry. With `probe_mmconfig` (segment 0 alone) that covers every PCI function present at boot, as far as the DMAR
/// table is right. Every I/O APIC of the MADT must be listed in a unit's scope too (also under INCLUDE_PCI_ALL, VT-d 8.3):
/// its interrupt messages go through that unit, and one listed nowhere would bypass interrupt remapping whatever its
/// redirection entries say (Linux turns interrupt remapping off then).
pub fn probe_iommu() -> (ArrayVec<u64, MAX_IOMMU_UNITS>, u8) {
    let acpi = tables();

    log::info!("ACPI: {:?}", acpi);

    let dmar = acpi.find_table::<Dmar>().expect("no DMAR table: VeriFlat needs VT-d DMA remapping");
    log::info!("DMAR: {:#?}", *dmar);

    let mut units = ArrayVec::new();
    let mut include_pci_all = false;
    let mut scopes: ArrayVec<Scope, MAX_DEVICE_SCOPES> = ArrayVec::new();
    let mut ioapics: ArrayVec<u8, MAX_DEVICE_SCOPES> = ArrayVec::new();
    for drhd in dmar.iter_remapping_structs().filter_map(|header| header.as_drhd()) {
        let (segment, base, flags) = (drhd.segment_number, drhd.register_base_address, drhd.flags);
        assert!(segment == 0, "DRHD for PCI segment {} is not supported", segment);
        include_pci_all |= flags & Drhd::INCLUDE_PCI_ALL != 0;
        let mut entries = 0usize;
        for (kind, enumeration_id, start_bus, path) in drhd.scope_entries() {
            entries += 1;
            if kind == Drhd::SCOPE_IOAPIC {
                ioapics.push(enumeration_id).expect("more DMAR device-scope entries than MAX_DEVICE_SCOPES");
            }
            if kind != Drhd::SCOPE_PCI_ENDPOINT && kind != Drhd::SCOPE_PCI_SUB_HIERARCHY {
                continue;
            }
            let Some((bus, device, function)) = scope_target(start_bus, path) else { continue };
            scopes.push(Scope::Function(bus, device, function)).expect("more DMAR device-scope entries than MAX_DEVICE_SCOPES");
            if kind == Drhd::SCOPE_PCI_SUB_HIERARCHY {
                if let Some((secondary, subordinate)) = crate::pci::bridge_buses(bus, device, function) {
                    scopes.push(Scope::Buses(secondary, subordinate)).expect("more DMAR device-scope entries than MAX_DEVICE_SCOPES");
                }
            }
        }
        log::info!("DRHD at {:#x}: flags {:#x}, {} device-scope entries", base, flags, entries);
        units.push(base).expect("more DRHD entries than MAX_IOMMU_UNITS");
    }
    assert!(!units.is_empty(), "DMAR has no DRHD entry: VeriFlat needs VT-d DMA remapping");
    if include_pci_all {
        log::info!("DMAR: a unit has INCLUDE_PCI_ALL, so every PCI function lies in a unit's scope");
    } else {
        let mut count = 0usize;
        for (bus, device, function) in crate::pci::all_functions() {
            let covered = scopes.iter().any(|&scope| match scope {
                Scope::Function(b, d, f) => (b, d, f) == (bus, device, function),
                Scope::Buses(secondary, subordinate) => (secondary..=subordinate).contains(&bus),
            });
            assert!(covered, "PCI {:02x}:{:02x}.{} lies in no VT-d unit's device scope: its DMA and interrupt requests would bypass remapping", bus, device, function);
            count += 1;
        }
        log::info!("DMAR: the device scopes cover all {} PCI functions", count);
    }
    let madt = acpi.find_table::<Madt>().expect("failed to find MADT");
    for entry in madt.get().entries() {
        if let MadtEntry::IoApic(ioapic) = entry {
            let id = ioapic.io_apic_id;
            assert!(ioapics.contains(&id), "I/O APIC {} lies in no VT-d unit's device scope: its interrupts would bypass remapping", id);
            log::info!("DMAR: I/O APIC {} lies in a unit's device scope", id);
        }
    }
    let width = dmar.host_address_width + 1;
    log::info!("DMAR host address width: {} bits", width);
    (units, width)
}

/// The PCI ECAM (MMCONFIG) windows of the MCFG table as `(base, size)`; empty without an MCFG. A window of a PCI
/// segment group other than 0 does not boot: no remapping unit covers that segment (`probe_iommu`).
pub fn probe_mmconfig() -> ArrayVec<(u64, u64), 8> {
    let acpi = tables();
    let mut windows = ArrayVec::new();
    if let Ok(mcfg) = acpi.find_table::<Mcfg>() {
        for entry in mcfg.get().entries() {
            let segment = entry.pci_segment_group;
            assert!(segment == 0, "MCFG lists PCI segment group {}: VeriFlat supports segment 0 only, the one its remapping units cover", segment);
            let (base, start, end) = (entry.base_address, entry.bus_number_start, entry.bus_number_end);
            let size = (end as u64 - start as u64 + 1) << 20;
            log::info!("MMCONFIG {:#x}..{:#x} (buses {}..={})", base, base + size, start, end);
            windows.push((base, size)).expect("more than 8 MCFG entries");
        }
    }
    windows
}
