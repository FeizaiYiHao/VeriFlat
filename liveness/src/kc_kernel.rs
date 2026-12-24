//! Round 40: the kernel side of two restrictions of the container kill, G37 and G38 (`kc_allowed`, `u_gaps.md`). In the user
//! projection of a well-formed kernel every container has room for the object pages that the retire step of a container kill
//! credits to it (`kernel_wf_implies_u_container_retire_room`), and the root process of a container that owns processes has
//! no parent (`kernel_wf_implies_u_root_process_parentless`). With the kill invariants' holds both restrictions of every
//! container killer follow (`kill_locks_held_and_u_kill_facts_implies_kc_retire_room_and_root_parentless`), so `kc_allowed`
//! asks nothing beyond its pages part, G36 (`kill_locks_held_and_u_kill_facts_and_pages_backed_implies_kc_allowed`).
//! The world theorems still take `kc_allowed` whole: dropping G37 and G38 from it needs `kernel_u_ownership_wf` to carry the
//! two facts, which changes the statements of the theorems that assume it.
use vstd::prelude::*;
use crate::*;
use crate::family_kill::*;
use crate::kill_container::*;
use veriflat_alloc_page::free_4k_page::kill_container_quota_fold::kernel_inv_implies_container_allocator_2m_quota_bounded;

verus! {
/// G37 as a fact of every container: its 4K and 2M quotas leave room for the five 4K and two 2M object pages of a retired
/// child container.
pub open spec fn u_container_retire_room(u: KernelU) -> bool {
    forall|x: RwLockContainerPtr| #![trigger u.ctn_mp[x].quota_4k] #![trigger u.ctn_mp[x].quota_2m]
        u.ctn_mp.dom().contains(x) ==> u.ctn_mp[x].quota_4k + 5 <= usize::MAX && u.ctn_mp[x].quota_2m + 2 <= usize::MAX
}

/// G38 as a fact of every container: the root process of a container that owns processes has no parent.
pub open spec fn u_root_process_parentless(u: KernelU) -> bool {
    forall|x: RwLockContainerPtr| #![trigger u.ctn_mp[x].root_prc]
        u.ctn_mp.dom().contains(x) && !u.ctn_mp[x].owned_prcs.is_empty() ==> u.prc_mp[u.ctn_mp[x].root_prc].parent is None
}

/// G37, kernel side: a container's 4K and 2M quotas are at most the free pages of its allocators, which are at most
/// `NUM_PAGES * 4096 + NUM_CPUS * ALLOCATOR_MAX_WATERMARK`.
pub proof fn kernel_wf_implies_u_container_retire_room(krnl: &KernelK)
    requires krnl.inv(),
    ensures u_container_retire_room(kernel_k_to_kernel_u(*krnl)),
{
    let u = kernel_k_to_kernel_u(*krnl);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    assert forall|x: RwLockContainerPtr| #![trigger u.ctn_mp[x].quota_4k] #![trigger u.ctn_mp[x].quota_2m]
        u.ctn_mp.dom().contains(x) implies u.ctn_mp[x].quota_4k + 5 <= usize::MAX && u.ctn_mp[x].quota_2m + 2 <= usize::MAX by {
        kernel_container_projection_at(krnl, x);
        kernel_inv_implies_container_allocator_4k_quota_bounded(krnl, x);
        kernel_inv_implies_container_allocator_2m_quota_bounded(krnl, x);
    };
}

/// G38, kernel side: the root of a container's process tree has depth 0, and a member with a parent is a child of a member,
/// one level deeper, so the root has no parent.
pub proof fn kernel_wf_implies_u_root_process_parentless(krnl: &KernelK)
    requires krnl.inv(),
    ensures u_root_process_parentless(kernel_k_to_kernel_u(*krnl)),
{
    let u = kernel_k_to_kernel_u(*krnl);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    assert forall|x: RwLockContainerPtr| #![trigger u.ctn_mp[x].root_prc]
        u.ctn_mp.dom().contains(x) && !u.ctn_mp[x].owned_prcs.is_empty() implies u.prc_mp[u.ctn_mp[x].root_prc].parent is None by {
        let root = krnl.ctn_mp.spec_index(x).view().root_prc;
        let tree = krnl.ctn_mp.spec_index(x).view_ghost().owned_prcs.view();
        kernel_container_projection_at(krnl, x);
        reveal(container_process_tree_wf); reveal(process_root_wf); reveal(process_children_parent_wf);
        assert(process_tree_wf(root, tree, krnl.prc_mp));
        kernel_process_projection_at(krnl, root);
        if krnl.prc_mp.spec_index(root).view_rodata().view().parent is Some {
            let q = krnl.prc_mp.spec_index(root).view_rodata().view().parent->Some_0;
            assert(tree.contains(q) && krnl.prc_mp.spec_index(q).view().children.view().contains(root));
        }
    };
}

/// A container killer's G37 and G38 restrictions follow from the two facts: its own container and its target are in the
/// container map by its holds (`kc_holds`).
pub proof fn kill_locks_held_and_u_kill_facts_implies_kc_retire_room_and_root_parentless(u: KernelU, c: CpuId)
    requires kill_locks_held(u), in_kill(u, c), kill_ctn(u, c), u_container_retire_room(u), u_root_process_parentless(u),
    ensures kc_retire_room(u, c), kc_root_parentless(u, c),
{ kill_holds_at(u, c); }

/// With the kill invariants' holds and the two facts, `kc_allowed` holds once every container killer has its pages part
/// (G36).
pub proof fn kill_locks_held_and_u_kill_facts_and_pages_backed_implies_kc_allowed(u: KernelU)
    requires
        kill_locks_held(u), u_container_retire_room(u), u_root_process_parentless(u),
        forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_kill(u, c) && kill_ctn(u, c) ==> kc_pages_backed(u, c),
    ensures kc_allowed(u),
{
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_kill(u, c) && kill_ctn(u, c)
        implies kc_root_parentless(u, c) && kc_pages_backed(u, c) && kc_retire_room(u, c) by {
        kill_locks_held_and_u_kill_facts_implies_kc_retire_room_and_root_parentless(u, c);
    };
}
} // verus!
