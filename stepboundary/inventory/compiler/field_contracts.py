"""Recognize the immediate old/final form of checked lock-family projections."""


ALLOCATOR_PAYLOAD = "allocator_payload_holdings_kept"
ALLOCATOR_SCOPE = "local-AllocatorMap"
ALLOCATOR_OWNER = "< const SIZE : usize > UnLockedMap < usize , PageAllocator < SIZE > >".split()

FIELD_POSTCONDITIONS = (
    ALLOCATOR_PAYLOAD,
    "other_thread_holdings_kept", "other_thread_reader_holdings_and_payload_kept", "other_thread_cells_kept",
)
FIELD_CONTAINERS = ("LockedMap", "LockedArray", "LockedArray2D", "TokenLock")
CONTAINER_PEER_SCOPE = "local-ContainerLockedMap-peer-cells"
FIELD_SCOPES = (*tuple(f"local-{container}" for container in FIELD_CONTAINERS), ALLOCATOR_SCOPE, CONTAINER_PEER_SCOPE)


def named_field_contract(fn, clause):
    if len(clause) <= 13 or clause[:2] != ["final", "("] or clause[-1] != ")":
        return None
    subject = clause[2]
    name = clause[5]
    if clause[3:12] != [")", ".", name, "(", "old", "(", subject, ")", ","]:
        return None
    if name not in FIELD_POSTCONDITIONS:
        return None

    if name == ALLOCATOR_PAYLOAD:
        if (subject == "self" and fn.mutable_self() and fn.owner == ALLOCATOR_OWNER
                and any(param in fn.params and clause[12:] == actor
                        for param, actor in ALLOCATOR_ACTORS)):
            return ALLOCATOR_SCOPE, name, ""
        return None
    if subject == "self" and fn.mutable_self():
        for container in FIELD_CONTAINERS:
            if container in fn.owner and (container == "LockedMap" or name == "other_thread_holdings_kept"):
                return f"local-{container}", name, ""
    if name == "other_thread_holdings_kept" and any(subject in param and "&" in param and "mut" in param
           and any(token in {"ProcessLockedMap", "ContainerLockedMap"} for token in param)
           for param in fn.params):
        return "local-LockedMap", name, ""
    return None


PEER_ALIGNMENT = "typed_lock_map_aligned"
PEER_ALIGNMENT_SCOPE = "local-LockedMap-peer-alignment"
ACTOR_PARAM = "Tracked ( lctx ) : Tracked < & LocalContext >".split()
ALLOCATOR_ACTORS = (
    (ACTOR_PARAM, "lctx . thread_id ( ) )".split()),
    ("Tracked ( lctx ) : Tracked < & mut LocalContext >".split(), "old ( lctx ) . thread_id ( ) )".split()),
)
PEER_ALIGNMENT_CLAUSES = [
    "forall | held : Map < usize".split(),
    "TypedHeldLock >".split(),
    ("peer : LockThreadId | # ! [ trigger final ( self ) . typed_lock_map_aligned ( held , peer ) ] "
     "peer != lctx . thread_id ( ) & & old ( self ) . typed_lock_map_aligned ( held , peer ) "
     "==> final ( self ) . typed_lock_map_aligned ( held , peer )").split(),
]


def peer_alignment_contract(fn):
    if (fn.name in {"insert_with_perm", "remove_with_perm"} and "LockedMap" in fn.owner
            and fn.mutable_self() and ACTOR_PARAM in fn.params):
        for index in range(len(fn.ensures) - len(PEER_ALIGNMENT_CLAUSES) + 1):
            if fn.ensures[index:index + len(PEER_ALIGNMENT_CLAUSES)] == PEER_ALIGNMENT_CLAUSES:
                return PEER_ALIGNMENT_SCOPE, PEER_ALIGNMENT, "", ""
    return None


CONTAINER_PEER_CLAUSES = [
    "forall | key : RwLockContainerPtr".split(),
    ("peer : LockThreadId | "
     "# ! [ trigger final ( ctn_mp ) . spec_index ( key ) . locked_by_thread ( peer ) ] "
     "# ! [ trigger old ( ctn_mp ) . spec_index ( key ) . locked_by_thread ( peer ) ] "
     "old ( ctn_mp ) . dom ( ) . contains ( key ) & & peer != lctx . thread_id ( ) ==> { "
     "let before = old ( ctn_mp ) . spec_index ( key ) ; "
     "let after = final ( ctn_mp ) . spec_index ( key ) ; "
     "& & & after . locked_by_thread ( peer ) == before . locked_by_thread ( peer ) "
     "& & & before . locked_by_thread ( peer ) ==> { "
     "& & & after == before "
     "& & & final ( ctn_mp ) . lock_id_by_key ( key ) == old ( ctn_mp ) . lock_id_by_key ( key ) } }").split(),
]


def container_peer_cells_contract(fn):
    """Bind the exact checked field clause to the container map and tracked actor."""
    if (fn.name not in {"container_map_take_parent_node", "container_map_push_child"}
            or "ctn_mp : & mut ContainerLockedMap".split() not in fn.params
            or ACTOR_PARAM not in fn.params):
        return None
    for index in range(len(fn.ensures) - len(CONTAINER_PEER_CLAUSES) + 1):
        if fn.ensures[index:index + len(CONTAINER_PEER_CLAUSES)] == CONTAINER_PEER_CLAUSES:
            return CONTAINER_PEER_SCOPE, "inline peer-cell projection", "", ""
    return None
