use vstd::prelude::*;
use crate::*;

verus! {
proof fn equal_values_implies_iset_fold_int_sum_eq<A>(s: ISet<A>, lhs: spec_fn(A) -> int, rhs: spec_fn(A) -> int)
    requires
        s.finite(),
        forall|a: A| #![trigger s.contains(a)] s.contains(a) ==> lhs(a) == rhs(a),
    ensures
        s.fold(0int, |sum: int, a: A| sum + lhs(a)) == s.fold(0int, |sum: int, a: A| sum + rhs(a)),
    decreases s.len(),
{
    let lhs_fold = |sum: int, a: A| sum + lhs(a);
    let rhs_fold = |sum: int, a: A| sum + rhs(a);
    let pred = |part: ISet<A>| part.subset_of(s) ==> part.fold(0int, lhs_fold) == part.fold(0int, rhs_fold);
    assert(pred(ISet::empty())) by { vstd::iset::fold::lemma_fold_empty(0int, lhs_fold); vstd::iset::fold::lemma_fold_empty(0int, rhs_fold); };
    assert forall|part: ISet<A>, a: A|
        pred(part) && part.finite() && !part.contains(a)
        implies #[trigger] pred(part.insert(a)) by {
        if part.insert(a).subset_of(s) {
            assert(s.contains(a));
            vstd::iset::fold::lemma_fold_insert(part, 0int, lhs_fold, a);
            vstd::iset::fold::lemma_fold_insert(part, 0int, rhs_fold, a);
        }
    };
    vstd::iset::fold::lemma_finite_set_induct(s, pred);
}

pub proof fn equal_values_implies_set_fold_int_sum_eq<A>(s: Set<A>, lhs: spec_fn(A) -> int, rhs: spec_fn(A) -> int)
    requires
        forall|a: A| #![trigger s.contains(a)] s.contains(a) ==> lhs(a) == rhs(a),
    ensures
        s.fold(0int, |sum: int, a: A| sum + lhs(a)) == s.fold(0int, |sum: int, a: A| sum + rhs(a)),
{ vstd::set::lemma_to_iset_finite(s); equal_values_implies_iset_fold_int_sum_eq(s.to_iset(), lhs, rhs); }

pub proof fn empty_set_implies_set_fold_int_sum_zero<A>(s: Set<A>, value: spec_fn(A) -> int)
    requires
        s =~= Set::<A>::empty(),
    ensures
        s.fold(0int, |sum: int, a: A| sum + value(a)) == 0,
{
    let fold = |sum: int, a: A| sum + value(a);
    vstd::iset::fold::lemma_fold_empty(0int, fold);
    assert(s.to_iset() =~= ISet::<A>::empty());
}

pub proof fn singleton_set_implies_set_fold_int_sum_eq_member<A>(s: Set<A>, member: A, value: spec_fn(A) -> int)
    requires
        s =~= Set::<A>::empty().insert(member),
    ensures
        s.fold(0int, |sum: int, a: A| sum + value(a)) == value(member),
{
    let fold = |sum: int, a: A| sum + value(a);
    vstd::iset::fold::lemma_fold_empty(0int, fold);
    vstd::iset::fold::lemma_fold_insert(ISet::<A>::empty(), 0int, fold, member);
    assert(s.to_iset() =~= ISet::<A>::empty().insert(member));
}

proof fn nonneg_values_implies_iset_fold_int_sum_nonneg<A>(s: ISet<A>, value: spec_fn(A) -> int)
    requires
        s.finite(),
        forall|a: A| #![trigger s.contains(a)] s.contains(a) ==> value(a) >= 0,
    ensures
        s.fold(0int, |sum: int, a: A| sum + value(a)) >= 0,
    decreases s.len(),
{
    let fold = |sum: int, a: A| sum + value(a);
    let pred = |part: ISet<A>| part.subset_of(s) ==> part.fold(0int, fold) >= 0;
    assert(pred(ISet::empty())) by { vstd::iset::fold::lemma_fold_empty(0int, fold); };
    assert forall|part: ISet<A>, a: A|
        pred(part) && part.finite() && !part.contains(a)
        implies #[trigger] pred(part.insert(a)) by { if part.insert(a).subset_of(s) { assert(s.contains(a)); vstd::iset::fold::lemma_fold_insert(part, 0int, fold, a); }; };
    vstd::iset::fold::lemma_finite_set_induct(s, pred);
}

pub proof fn nonneg_values_implies_set_fold_int_sum_nonneg<A>(s: Set<A>, value: spec_fn(A) -> int)
    requires
        forall|a: A| #![trigger s.contains(a)] s.contains(a) ==> value(a) >= 0,
    ensures
        s.fold(0int, |sum: int, a: A| sum + value(a)) >= 0,
{ vstd::set::lemma_to_iset_finite(s); nonneg_values_implies_iset_fold_int_sum_nonneg(s.to_iset(), value); }

pub proof fn nonneg_values_implies_set_fold_int_sum_ge_member<A>(s: Set<A>, value: spec_fn(A) -> int, member: A)
    requires
        s.contains(member),
        forall|a: A| #![trigger s.contains(a)] s.contains(a) ==> value(a) >= 0,
    ensures
        s.fold(0int, |sum: int, a: A| sum + value(a)) >= value(member),
{
    let is = s.to_iset();
    let rest = is.remove(member);
    let fold = |sum: int, a: A| sum + value(a);
    vstd::set::lemma_to_iset_finite(s);
    nonneg_values_implies_iset_fold_int_sum_nonneg(rest, value);
    vstd::iset::fold::lemma_fold_insert(rest, 0int, fold, member);
}

pub proof fn one_value_changed_implies_set_fold_int_sum_changed_by<A>(s: Set<A>, pre: spec_fn(A) -> int, post: spec_fn(A) -> int, changed: A, delta: int)
    requires
        s.contains(changed),
        post(changed) == pre(changed) + delta,
        forall|a: A| #![trigger s.contains(a)] s.contains(a) && a != changed ==> post(a) == pre(a),
    ensures
        s.fold(0int, |sum: int, a: A| sum + post(a)) == s.fold(0int, |sum: int, a: A| sum + pre(a)) + delta,
{
    let is = s.to_iset();
    let rest = is.remove(changed);
    let pre_fold = |sum: int, a: A| sum + pre(a);
    let post_fold = |sum: int, a: A| sum + post(a);
    vstd::set::lemma_to_iset_finite(s);
    vstd::iset::lemma_iset_remove_finite(is, changed);
    equal_values_implies_iset_fold_int_sum_eq(rest, pre, post);
    vstd::iset::fold::lemma_fold_insert(rest, 0int, pre_fold, changed);
    vstd::iset::fold::lemma_fold_insert(rest, 0int, post_fold, changed);
}

pub proof fn zero_value_insert_implies_set_fold_int_sum_unchanged<A>(s: Set<A>, pre: spec_fn(A) -> int, post: spec_fn(A) -> int, inserted: A)
    requires
        !s.contains(inserted),
        post(inserted) == 0,
        forall|a: A| #![trigger s.contains(a)] s.contains(a) ==> post(a) == pre(a),
    ensures
        s.insert(inserted).fold(0int, |sum: int, a: A| sum + post(a)) == s.fold(0int, |sum: int, a: A| sum + pre(a)),
{
    let post_fold = |sum: int, a: A| sum + post(a);
    equal_values_implies_set_fold_int_sum_eq(s, post, pre);
    vstd::iset::fold::lemma_fold_insert(s.to_iset(), 0int, post_fold, inserted);
    assert(s.insert(inserted).to_iset() =~= s.to_iset().insert(inserted));
}

pub proof fn member_remove_implies_set_fold_int_sum_minus_member<A>(s: Set<A>, pre: spec_fn(A) -> int, post: spec_fn(A) -> int, removed: A)
    requires
        s.contains(removed),
        forall|a: A| #![trigger s.contains(a)] s.contains(a) && a != removed ==> post(a) == pre(a),
    ensures
        s.remove(removed).fold(0int, |sum: int, a: A| sum + post(a)) == s.fold(0int, |sum: int, a: A| sum + pre(a)) - pre(removed),
{
    let rest = s.remove(removed);
    let pre_fold = |sum: int, a: A| sum + pre(a);
    equal_values_implies_set_fold_int_sum_eq(rest, post, pre);
    vstd::set::lemma_to_iset_finite(rest);
    vstd::iset::fold::lemma_fold_insert(rest.to_iset(), 0int, pre_fold, removed);
    assert(s.to_iset() =~= rest.to_iset().insert(removed));
}

/// Transferring an amount between two members preserves the sum.
pub proof fn two_values_transfer_implies_set_fold_int_sum_unchanged<A>(s: Set<A>, pre: spec_fn(A) -> int, post: spec_fn(A) -> int, source: A, target: A, amount: int)
    requires
        source != target,
        s.contains(source),
        s.contains(target),
        post(source) == pre(source) - amount,
        post(target) == pre(target) + amount,
        forall|a: A| #![trigger s.contains(a)] s.contains(a) && a != source && a != target ==> post(a) == pre(a),
    ensures
        s.fold(0int, |sum: int, a: A| sum + post(a)) == s.fold(0int, |sum: int, a: A| sum + pre(a)),
{
    let middle = |a: A| if a == source { post(a) } else { pre(a) };
    one_value_changed_implies_set_fold_int_sum_changed_by(s, pre, middle, source, -amount);
    one_value_changed_implies_set_fold_int_sum_changed_by(s, middle, post, target, amount);
}

/// With nonnegative values, the sum over a set is at least the sum of the values of two distinct members.
pub proof fn nonneg_values_implies_set_fold_int_sum_ge_two_members<A>(s: Set<A>, value: spec_fn(A) -> int, first: A, second: A)
    requires
        first != second,
        s.contains(first),
        s.contains(second),
        forall|a: A| #![trigger s.contains(a)] s.contains(a) ==> value(a) >= 0,
    ensures
        s.fold(0int, |sum: int, a: A| sum + value(a)) >= value(first) + value(second),
{
    member_remove_implies_set_fold_int_sum_minus_member(s, value, value, first);
    nonneg_values_implies_set_fold_int_sum_ge_member(s.remove(first), value, second);
}
}
