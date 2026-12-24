//! Noninterference between pairwise isolated container subtrees over the kernel's user-visible step
//! specifications.
//!
//! Each syscall is a sequence of `KernelStep`s that may interleave with steps of other cpus, so
//! unwinding is per step: for every step specification, (1) a step taken by a thread of A leaves
//! B's `domain_view` unchanged (local respect), and (2) a step taken by a thread of A or B preserves
//! `isolated`. `trace_ni_at` composes them over a trace of steps of two domains A and B. Because
//! `isolated` depends only on the two domain views in well-formed states, a step of a third isolated domain keeps A and B
//! isolated (`third_domain_step_implies_isolated_preserved`), and
//! `pairwise_isolated_domains_trace_implies_isolated_and_view_unchanged` covers traces of any set of
//! pairwise isolated domains. The theorem is about direct interference, as in Atmosphere: the domains
//! of the set may each share endpoints and pages with a third party, such as a common server or an
//! ancestor container. Steps of that party, including an ancestor killing a domain, are not steps of
//! these traces, and that it does not relay between the domains is a property of its user program,
//! which enters here only as the honest-peer conditions of `trace_ni_at`.
//!
//! Output consistency: the kernel pins each syscall's result to the user state at entry
//! (`*_syscall_result`; a call that write-locks its container in its first step, `ContainerLock`, pins its later checks to the
//! state its second section starts from, and its result is a function of both states, and `ipc_entry_result` and `ipc_reply_and_receive_entry_result` for the IPC rejections; mmap
//! returns the state it decided in, which on success is the state its first step starts from), and
//! each `*_oc` lemma shows that result reads only the caller's `domain_view` plus the listed peer-side
//! objects: whether the IPC peer or the recorded caller is killed for the entry rejections, the calling
//! head's payload for the acceptance result, and the peer thread with the handed-over cpu or its process
//! for a PCI function, its payload endpoint or container, or its process and container for the
//! rendezvous, endpoint transfer, and pages check results. The PCI claim result needs B disjoint from some
//! other domain, which keeps the root container out of B. With `trace_ni_at`, steps of A between two states
//! leave B's results unchanged.
//!
//! PCI functions and device memory: a function sits in the page-table function array of the process that owns
//! it, so `domain_view` holds the attach state of exactly the domain's functions. A BAR mapping maps a page or 2M
//! chunk of a BAR of a function its process owns, and `kernel_u_io_leaf_wf` (proved from the kernel invariant)
//! says that every IO leaf maps a BAR page of a function of its process and that no RAM leaf covers a BAR page,
//! so `memory_iso` covers device memory with no further premise.
//!
//! Object pointers and page addresses returned on success come from the shared global
//! allocator and are guaranteed only to be fresh, so which pointer or page a domain receives can
//! depend on allocations by other domains. This allocator channel is outside the proof.
//! Each `merge_2m` step exchanges 512 4K quota for one 2M quota and has local-respect and isolation obligations.
//! Its fragmentation-dependent returned count is not covered by deterministic output consistency.
//! The kernel's four pending-write events (a user store issued or committed, a DMA request issued or completed) change no
//! U state (`kernel_k_*_implies_u_unchanged` in `src/kernel/kernel_step_wrappers/env_steps.rs`), so `StepLabel` has none.
//! User code changing its own cpu's extended registers (`FpRegsChanged`) changes only the `fp` of the thread that cpu runs, which
//! belongs to the cpu's domain; a killed or zombie thread shows no `fp`, so content dropped at a kill or a zombie exit reaches no view.
//! PCIDs are per container: each container keeps its own stack of free PCIDs, so `new_process_share_pcid` (syscall 74), whose
//! child takes the calling process's PCID (`NewProcessSharePcidEnter`, then the publish, share, and finish steps of
//! `new_process`), shares a PCID only inside one container, and the release of a PCID at exit or zombification reads only
//! processes of that container (`process_sole_live_pcid_holder`), all inside the domain view.
#![feature(adt_const_params)]

use vstd::prelude::*;

use veriflat_kernel_core::*;
use veriflat_u_facts::*;

pub mod domain;
pub mod isolation;
pub mod ni_container_lock;
pub mod ni_alloc_quota;
pub mod ni_return_quota;
pub mod ni_schedule;
pub mod ni_rebalance;
pub mod ni_cpu_hotplug;
pub mod ni_new_thread;
pub mod ni_new_endpoint;
pub mod ni_mmap_4k;
pub mod ni_unmap_4k;
pub mod ni_mmap_2m;
pub mod ni_unmap_2m;
pub mod ni_mmap_1g;
pub mod ni_unmap_1g;
pub mod ni_iommu_map_4k;
pub mod ni_iommu_unmap_4k;
pub mod ni_ipc;
pub mod ni_set_pager;
pub mod ni_new_process;
pub mod ni_new_container;
pub mod ni_share_4k;
pub mod ni_share_caller_4k;
pub mod ni_unmap_caller_4k;
pub mod ni_pci;
pub mod ni_pci_bar;
pub mod ni_kill_container;
pub mod ni_kill_process;
pub mod ni_kill_empty;
pub mod ni_thread_exit;
pub mod ni_trap;
pub mod ni_env;
pub mod theorem;
pub mod two_run;
pub mod two_run_results;

pub use domain::*;
pub use isolation::*;
pub use theorem::*;
pub use two_run::*;

verus! {
global size_of usize == 8;
}
