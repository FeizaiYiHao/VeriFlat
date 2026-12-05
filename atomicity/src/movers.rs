//! Commutation lemmas: one per row of the mover table, and the two generic swap lemmas that dispatch to them.
//!
//! # Mover table
//!
//! A right row `<kind>_then_other_cpu_step_implies_swap_equivalent` moves a step of cpu `c` after one step of another
//! cpu `d`; a left row `other_cpu_step_then_<kind>_implies_swap_equivalent` moves it before. Each row holds for every
//! step of `d` except the reported cells below, which its premises exclude.
//!
//! | Step                               | Mover    | `<kind>`                 | Right row         | Left row              |
//! |------------------------------------|----------|--------------------------|-------------------|-----------------------|
//! | `Acquire`                          | Right    | `acquire`                | proved            | not a left mover      |
//! | `AcquireRefused { Killed }`        | Right    | `refused_killed`         | proved            | not a left mover      |
//! | `AcquireRefused { DepthConflict }` | Both     | `refused_depth_conflict` | proved            | proved                |
//! | `AcquireAndMark`                   | NonMover | none                     | none              | none                  |
//! | `Release`                          | Left     | `release`                | not a right mover | proved                |
//! | `Downgrade`                        | Left     | `downgrade`              | not a right mover | proved                |
//! | `MarkKill`                         | Left     | `mark_kill`              | not a right mover | proved                |
//! | `Unkill`                           | Right    | `unkill`                 | proved            | not a left mover (Q2) |
//! | `Read`                             | Both     | `read`                   | proved            | proved                |
//! | `Write`                            | Both     | `write`                  | proved            | proved                |
//! | `Insert`                           | Both     | `insert`                 | proved            | proved                |
//! | `Remove`                           | Both     | `remove`                 | proved            | proved                |
//! | `WordLoad { entry: Some(_) }`      | Both     | `covered_word_load`      | proved            | proved                |
//! | `WordStore { entry: Some(_) }`     | Both     | `covered_word_store`     | proved            | proved                |
//! | `WordLoad`, `WordStore` (`None`)   | NonMover | none                     | none              | none                  |
//! | `Ghost`, `Boundary`, `Env`         | Both     | `no_op`                  | proved            | proved                |
//!
//! # Reported cells
//!
//! Each cell below is a pair of steps of two cpus that does not commute in the model. A row lemma excludes it by the
//! premise of its group; Phase 3 discharges that premise from trace hypotheses.
//!
//! `word_steps_disjoint` (the model does not tie a needflush entry to its word, so two cpus can hold the entries of
//! two accesses to one word):
//! - A covered `WordLoad` of `w` by `c` and a `WordStore` to `w` by `d`, in either order: `c` loads `w` under its
//!   entry, `d` stores `w` under another entry or none. Swapped, `c` loads the other value.
//! - Two `WordStore`s to `w`: `c` stores `v1` and `d` stores `v2`, each under its own entry.
//!   Swapped, `w` ends at `v1` instead of `v2`.
//!
//! `insert_remove_footprints_disjoint`:
//! - `Remove(o)` by `c`, then `Insert(o)` by `d`: `c` removes `o`, and `d` inserts a new object with the same id.
//!   Swapped, the insert is not enabled: `o` is still present.
//! - `Read(w)` or `Write(w)` by `c` covered by its write hold of the parent `t`, then `Remove(w)` of the free `w` by
//!   `d`. Swapped, the access is not enabled: `w` is absent.
//! - `Insert(o)` by `c`, then `AcquireRefused(o)` by `d`: the refusal names the new cell. Swapped, the refusal is not
//!   enabled: `o` is absent.
//! - `AcquireRefused(o)` by `d` (either refusal), then `Remove(o)` by `c`: `d` names `o`, then `c` removes it.
//!   Swapped, the refusal is not enabled: `o` is absent.
//! - `Release(o)` by `d`, then `Remove(o)` by `c`: `d` releases its last hold of `o`, and `c` removes the free `o`.
//!   Swapped, the remove is not enabled: `d` still holds `o`.
//!
//! `refusals_kept`:
//! - `AcquireRefused { Killed }(o)` by `c`, then `Unkill(o)` by `d` (Q2): `c`'s `wlock_unless_killed` of cpu `o` is
//!   refused, and `d`, which write-holds `o`, clears its mark. Swapped, the refusal is not enabled. Phase 3 carries
//!   this cell as the IPI-protocol hypothesis (TCB item (c)).
//!
//! The kernel's result specs now admit the conflict error without reference to the entry state (commit 2c794886), and
//! the instant-level fact that a shallower holder existed at the attempt is TCB item (d) of `lib.rs`, which the
//! liveness crate takes as its witness hypothesis.
use vstd::prelude::*;
use crate::*;

verus! {
/// Not two word steps on the same word unless both are loads: with a store among them the word footprints differ.
pub open spec fn word_steps_disjoint<O, V>(s_c: SectionStep<O, V>, s_d: SectionStep<O, V>) -> bool {
    s_c is WordStore || s_d is WordStore ==> word_footprint(s_c) != word_footprint(s_d)
}

/// `s_a` adds or removes the object that `s_b` names, in a pair that does not commute: an `Insert` and an
/// `AcquireRefused`, or a `Remove` and an `Insert`, `Read`, `Write`, `AcquireRefused` or `Release`.
pub open spec fn adds_or_removes_object_named_by<O, V>(s_a: SectionStep<O, V>, s_b: SectionStep<O, V>) -> bool {
    &&& footprint(s_a) == footprint(s_b)
    &&& s_a is Insert && s_b is AcquireRefused
        || s_a is Remove && (s_b is Insert || s_b is Read || s_b is Write || s_b is AcquireRefused || s_b is Release)
}

/// Neither step adds or removes an object that the other step names, in a pair that does not commute.
pub open spec fn insert_remove_footprints_disjoint<O, V>(s_c: SectionStep<O, V>, s_d: SectionStep<O, V>) -> bool {
    !adds_or_removes_object_named_by(s_c, s_d) && !adds_or_removes_object_named_by(s_d, s_c)
}

/// `s` changes what an `AcquireRefused` of `obj` with `refusal` observed: an `Unkill` clears the mark.
pub open spec fn changes_refusal_observation<O, V>(s: SectionStep<O, V>, obj: O, refusal: Refusal) -> bool {
    match s {
        SectionStep::Unkill { obj: o } => o == obj && refusal is Killed,
        _ => false,
    }
}

/// Neither step is an `AcquireRefused` whose observation the other step changes.
pub open spec fn refusals_kept<O, V>(s_c: SectionStep<O, V>, s_d: SectionStep<O, V>) -> bool {
    &&& s_c is AcquireRefused ==> !changes_refusal_observation(s_d, s_c->AcquireRefused_obj, s_c->AcquireRefused_refusal)
    &&& s_d is AcquireRefused ==> !changes_refusal_observation(s_c, s_d->AcquireRefused_obj, s_d->AcquireRefused_refusal)
}

/// A step leaves every hold of another cpu, and every hold of an object outside its footprint, as it was.
pub proof fn step_enabled_implies_other_holds_unchanged<O: CoveredBy, V>(st: SectionState<O, V>, cpu: CpuId, s: SectionStep<O, V>)
    requires step_enabled(st, cpu, s),
    ensures
        forall|o: O, c: CpuId| #![trigger held_by(st, o, c)] #![trigger held_by(step_apply(st, cpu, s), o, c)]
            c != cpu || !footprint(s).contains(o) ==> held_by(step_apply(st, cpu, s), o, c) == held_by(st, o, c),
{
}

pub proof fn step_enabled_and_hierarchy_wf_implies_hierarchy_wf_after<O: CoveredBy, V>(st: SectionState<O, V>, cpu: CpuId, s: SectionStep<O, V>)
    requires hierarchy_wf(st), step_enabled(st, cpu, s),
    ensures hierarchy_wf(step_apply(st, cpu, s)),
{
    step_enabled_implies_other_holds_unchanged(st, cpu, s);
    match s {
        SectionStep::Write { obj, .. } | SectionStep::MarkKill { obj, .. } | SectionStep::Unkill { obj } => {
            assert(hierarchy_wf(step_apply(st, cpu, s))) by {
                assert(held_by(step_apply(st, cpu, s), obj, cpu) == held_by(st, obj, cpu));
            };
        },
        SectionStep::Acquire { .. } | SectionStep::AcquireRefused { .. } | SectionStep::AcquireAndMark { .. }
        | SectionStep::Release { .. } | SectionStep::Downgrade { .. } | SectionStep::Read { .. }
        | SectionStep::Insert { .. } | SectionStep::Remove { .. } | SectionStep::WordLoad { .. }
        | SectionStep::WordStore { .. } | SectionStep::Ghost | SectionStep::Boundary | SectionStep::Env => {},
    }
}

pub proof fn acquire_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Acquire, step_enabled(st, c, s_c), step_enabled(step_apply(st, c, s_c), d, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Acquire { token, .. } => {
            assert(st_cd == st_dc) by {
                let m = readers_or_empty(st.objs[s_c->Acquire_obj].lock);
                assert(m.insert(c, s_c->Acquire_token).insert(d, token) =~= m.insert(d, token).insert(c, s_c->Acquire_token));
                assert(st_cd.objs =~= st_dc.objs);
            };
        },
        SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. } | SectionStep::Write { .. }
        | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. } | SectionStep::Insert { .. } => {
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        SectionStep::Release { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_cd == st_dc) by {
                let m = readers_or_empty(st.objs[s_c->Acquire_obj].lock);
                assert(m.insert(c, s_c->Acquire_token).remove(d) =~= m.remove(d).insert(c, s_c->Acquire_token));
                assert(m.remove(d).dom().is_empty() ==> m.remove(d) =~= Map::<LockThreadId, LockToken>::empty());
                assert(st_cd.objs =~= st_dc.objs);
            };
        },
        SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        _ => {},
    }
}

pub proof fn refused_killed_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is AcquireRefused, s_c->AcquireRefused_refusal is Killed, step_enabled(st, c, s_c), step_enabled(step_apply(st,
        c, s_c), d, s_d), insert_remove_footprints_disjoint(s_c, s_d), refusals_kept(s_c, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
}

pub proof fn refused_depth_conflict_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId,
    s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is AcquireRefused, s_c->AcquireRefused_refusal is DepthConflict, step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d), insert_remove_footprints_disjoint(s_c, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
}

pub proof fn unkill_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Unkill, step_enabled(st, c, s_c), step_enabled(step_apply(st, c, s_c), d, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Acquire { .. } | SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. }
        | SectionStep::Write { .. } | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. }
        | SectionStep::Insert { .. } => {
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        _ => {},
    }
}

pub proof fn read_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Read, step_enabled(st, c, s_c), step_enabled(step_apply(st,
        c, s_c), d, s_d), insert_remove_footprints_disjoint(s_c, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
    match s_d {
        SectionStep::Write { obj: o, .. } => {
            assert(step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c)) by {
                assert(o.parent() is Some && held_by(st, o, d) ==> held_by(st, o.parent()->Some_0, d));
            };
        },
        _ => {},
    }
}

pub proof fn write_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Write, step_enabled(st, c, s_c), step_enabled(step_apply(st,
        c, s_c), d, s_d), insert_remove_footprints_disjoint(s_c, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Acquire { .. } | SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. }
        | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. } | SectionStep::Insert { .. } => {
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        SectionStep::Read { obj: o } => {
            assert(o != s_c->Write_obj) by {
                assert(o.parent() is Some && held_by(st, o, c) ==> held_by(st, o.parent()->Some_0, c));
                assert(o.parent() is Some && held_by(st, o, d) ==> held_by(st, o.parent()->Some_0, d));
            };
        },
        SectionStep::Write { obj: o, .. } => {
            assert(o != s_c->Write_obj) by {
                assert(o.parent() is Some && held_by(st, o, c) ==> held_by(st, o.parent()->Some_0, c));
                assert(o.parent() is Some && held_by(st, o, d) ==> held_by(st, o.parent()->Some_0, d));
            };
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        _ => {},
    }
}

pub proof fn insert_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Insert, step_enabled(st, c, s_c), step_enabled(step_apply(st,
        c, s_c), d, s_d), insert_remove_footprints_disjoint(s_c, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Acquire { .. } | SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. }
        | SectionStep::Write { .. } | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. }
        | SectionStep::Insert { .. } => {
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        _ => {},
    }
}

pub proof fn remove_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Remove, step_enabled(st, c, s_c), step_enabled(step_apply(st,
        c, s_c), d, s_d), insert_remove_footprints_disjoint(s_c, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Acquire { .. } | SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. }
        | SectionStep::Write { .. } | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. }
        | SectionStep::Insert { .. } => {
            step_enabled_implies_other_holds_unchanged(st, d, s_d);
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        SectionStep::AcquireRefused { .. } | SectionStep::Read { .. } | SectionStep::WordLoad { .. }
        | SectionStep::WordStore { .. } => {
            step_enabled_implies_other_holds_unchanged(st, d, s_d);
        },
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            step_enabled_implies_other_holds_unchanged(st, d, s_d);
            assert(st_cd == st_dc) by { assert(st_cd.objs =~= st_dc.objs); };
        },
        _ => {},
    }
}

pub proof fn covered_word_load_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is WordLoad, step_enabled(st, c, s_c), step_enabled(step_apply(st,
        c, s_c), d, s_d), word_steps_disjoint(s_c, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
}

pub proof fn covered_word_store_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is WordStore, step_enabled(st, c, s_c), step_enabled(step_apply(st,
        c, s_c), d, s_d), word_steps_disjoint(s_c, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
        },
        SectionStep::WordStore { .. } => { assert(st_cd == st_dc) by { assert(st_cd.words =~= st_dc.words); }; },
        _ => {},
    }
}

pub proof fn no_op_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Ghost || s_c is Boundary || s_c is Env,
        step_enabled(st, c, s_c), step_enabled(step_apply(st, c, s_c), d, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
}

pub proof fn other_cpu_step_then_refused_depth_conflict_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId,
    s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is AcquireRefused, s_c->AcquireRefused_refusal is DepthConflict, step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c), insert_remove_footprints_disjoint(s_c, s_d),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
}

pub proof fn other_cpu_step_then_release_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Release, step_enabled(st, d, s_d), step_enabled(step_apply(st, d, s_d), c, s_c),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    step_enabled_implies_other_holds_unchanged(st, d, s_d);
    match s_d {
        SectionStep::Acquire { token, .. } => {
            assert(st_dc == st_cd) by {
                let m = readers_or_empty(st.objs[s_c->Release_obj].lock);
                assert(m.insert(d, token).remove(c) =~= m.remove(c).insert(d, token));
                assert(m.remove(c).dom().is_empty() ==> m.remove(c) =~= Map::<LockThreadId, LockToken>::empty());
                assert(st_dc.objs =~= st_cd.objs);
            };
        },
        SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. } | SectionStep::Write { .. }
        | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. } | SectionStep::Insert { .. } => {
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        SectionStep::Release { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_dc == st_cd) by {
                let m = readers_or_empty(st.objs[s_c->Release_obj].lock);
                assert(m.remove(d).remove(c) =~= m.remove(c).remove(d));
                assert(st_dc.objs =~= st_cd.objs);
            };
        },
        SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        _ => {},
    }
}

pub proof fn other_cpu_step_then_downgrade_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Downgrade, step_enabled(st, d, s_d), step_enabled(step_apply(st, d, s_d), c, s_c),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Acquire { .. } | SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. }
        | SectionStep::Write { .. } | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. }
        | SectionStep::Insert { .. } => {
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        _ => {},
    }
}

pub proof fn other_cpu_step_then_mark_kill_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is MarkKill, step_enabled(st, d, s_d), step_enabled(step_apply(st, d, s_d), c, s_c),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Acquire { .. } | SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. }
        | SectionStep::Write { .. } | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. }
        | SectionStep::Insert { .. } => {
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        _ => {},
    }
}

pub proof fn other_cpu_step_then_read_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Read, step_enabled(st, d, s_d), step_enabled(step_apply(st, d, s_d), c, s_c),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
    match s_d {
        SectionStep::Write { obj: o, .. } => {
            assert(step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c)) by {
                assert(o.parent() is Some && held_by(st, o, c) ==> held_by(st, o.parent()->Some_0, c));
                assert(o.parent() is Some && held_by(st, o, d) ==> held_by(st, o.parent()->Some_0, d));
            };
        },
        _ => {},
    }
}

pub proof fn other_cpu_step_then_write_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Write, step_enabled(st, d, s_d), step_enabled(step_apply(st, d, s_d), c, s_c),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Acquire { .. } | SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. }
        | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. } | SectionStep::Insert { .. } => {
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        SectionStep::Read { obj: o } => {
            assert(o != s_c->Write_obj) by {
                assert(o.parent() is Some && held_by(st, o, c) ==> held_by(st, o.parent()->Some_0, c));
            };
        },
        SectionStep::Write { obj: o, .. } => {
            assert(o != s_c->Write_obj) by {
                assert(o.parent() is Some && held_by(st, o, c) ==> held_by(st, o.parent()->Some_0, c));
                assert(o.parent() is Some && held_by(st, o, d) ==> held_by(st, o.parent()->Some_0, d));
            };
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        _ => {},
    }
}

pub proof fn other_cpu_step_then_insert_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Insert, step_enabled(st, d, s_d), step_enabled(step_apply(st,
        d, s_d), c, s_c), insert_remove_footprints_disjoint(s_c, s_d),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Acquire { .. } | SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. }
        | SectionStep::Write { .. } | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. }
        | SectionStep::Insert { .. } => {
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        _ => {},
    }
}

pub proof fn other_cpu_step_then_remove_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Remove, step_enabled(st, d, s_d), step_enabled(step_apply(st,
        d, s_d), c, s_c), insert_remove_footprints_disjoint(s_c, s_d),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    step_enabled_implies_other_holds_unchanged(st, d, s_d);
    match s_d {
        SectionStep::Acquire { .. } | SectionStep::AcquireAndMark { .. } | SectionStep::Downgrade { .. }
        | SectionStep::Write { .. } | SectionStep::MarkKill { .. } | SectionStep::Unkill { .. }
        | SectionStep::Insert { .. } => {
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
            assert(st_dc == st_cd) by { assert(st_dc.objs =~= st_cd.objs); };
        },
        _ => {},
    }
}

pub proof fn other_cpu_step_then_covered_word_load_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is WordLoad, step_enabled(st, d, s_d), step_enabled(step_apply(st,
        d, s_d), c, s_c), word_steps_disjoint(s_c, s_d),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
}

pub proof fn other_cpu_step_then_covered_word_store_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is WordStore, step_enabled(st, d, s_d), step_enabled(step_apply(st,
        d, s_d), c, s_c), word_steps_disjoint(s_c, s_d),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
    let st_cd = step_apply(step_apply(st, c, s_c), d, s_d);
    let st_dc = step_apply(step_apply(st, d, s_d), c, s_c);
    match s_d {
        SectionStep::Release { .. } | SectionStep::Remove { .. } => {
            step_enabled_implies_other_holds_unchanged(st, c, s_c);
        },
        SectionStep::WordStore { .. } => { assert(st_dc == st_cd) by { assert(st_dc.words =~= st_cd.words); }; },
        _ => {},
    }
}

pub proof fn other_cpu_step_then_no_op_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), s_c is Ghost || s_c is Boundary || s_c is Env,
        step_enabled(st, d, s_d), step_enabled(step_apply(st, d, s_d), c, s_c),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
}

pub proof fn right_mover_then_other_cpu_step_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, c: CpuId, s_c: SectionStep<O, V>, d: CpuId, s_d: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), mover(s_c) is Right || mover(s_c) is Both, step_enabled(st, c, s_c), step_enabled(step_apply(st, c, s_c), d, s_d),
        word_steps_disjoint(s_c, s_d), insert_remove_footprints_disjoint(s_c, s_d), refusals_kept(s_c, s_d),
    ensures
        step_enabled(st, d, s_d),
        step_enabled(step_apply(st, d, s_d), c, s_c),
        step_apply(step_apply(st, c, s_c), d, s_d) == step_apply(step_apply(st, d, s_d), c, s_c),
        step_observes(st, c, s_c) == step_observes(step_apply(st, d, s_d), c, s_c),
        step_observes(step_apply(st, c, s_c), d, s_d) == step_observes(st, d, s_d),
{
    match s_c {
        SectionStep::Acquire { .. } => acquire_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::AcquireRefused { refusal: Refusal::Killed, .. } => refused_killed_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::AcquireRefused { refusal: Refusal::DepthConflict { .. }, .. } =>
            refused_depth_conflict_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::Unkill { .. } => unkill_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::Read { .. } => read_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::Write { .. } => write_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::Insert { .. } => insert_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::Remove { .. } => remove_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::WordLoad { .. } => covered_word_load_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::WordStore { .. } => covered_word_store_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::Ghost | SectionStep::Boundary | SectionStep::Env => no_op_then_other_cpu_step_implies_swap_equivalent(st, c, s_c, d, s_d),
        SectionStep::AcquireAndMark { .. } | SectionStep::Release { .. } | SectionStep::Downgrade { .. }
        | SectionStep::MarkKill { .. } => {},
    }
}

pub proof fn other_cpu_step_then_left_mover_implies_swap_equivalent<O: CoveredBy, V>(st: SectionState<O, V>, d: CpuId, s_d: SectionStep<O, V>, c: CpuId, s_c: SectionStep<O, V>)
    requires
        c != d, hierarchy_wf(st), mover(s_c) is Left || mover(s_c) is Both, step_enabled(st, d, s_d), step_enabled(step_apply(st, d, s_d), c, s_c),
        word_steps_disjoint(s_c, s_d), insert_remove_footprints_disjoint(s_c, s_d),
    ensures
        step_enabled(st, c, s_c),
        step_enabled(step_apply(st, c, s_c), d, s_d),
        step_apply(step_apply(st, d, s_d), c, s_c) == step_apply(step_apply(st, c, s_c), d, s_d),
        step_observes(st, d, s_d) == step_observes(step_apply(st, c, s_c), d, s_d),
        step_observes(step_apply(st, d, s_d), c, s_c) == step_observes(st, c, s_c),
{
    match s_c {
        SectionStep::AcquireRefused { refusal: Refusal::DepthConflict { .. }, .. } =>
            other_cpu_step_then_refused_depth_conflict_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::Release { .. } => other_cpu_step_then_release_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::Downgrade { .. } => other_cpu_step_then_downgrade_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::MarkKill { .. } => other_cpu_step_then_mark_kill_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::Read { .. } => other_cpu_step_then_read_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::Write { .. } => other_cpu_step_then_write_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::Insert { .. } => other_cpu_step_then_insert_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::Remove { .. } => other_cpu_step_then_remove_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::WordLoad { .. } => other_cpu_step_then_covered_word_load_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::WordStore { .. } => other_cpu_step_then_covered_word_store_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::Ghost | SectionStep::Boundary | SectionStep::Env => other_cpu_step_then_no_op_implies_swap_equivalent(st, d, s_d, c, s_c),
        SectionStep::Acquire { .. } | SectionStep::AcquireRefused { refusal: Refusal::Killed, .. } | SectionStep::AcquireAndMark { .. }
        | SectionStep::Unkill { .. } => {},
    }
}
}
