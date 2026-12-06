/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bach's bounds under a generalized Riemann hypothesis (source §10.5)

Source (Shoup, §10.5 *Notes*, quoted for Remark 11.7.1): under a generalization of the Riemann
hypothesis, Bach's result [10] implies:

> For every positive integer `n`, and every subgroup `G ⊊ Z_n^*`, the least positive integer `a`
> such that `[a]_n ∈ Z_n \ G` is at most `2(log n)²`, and the least positive integer `b` such that
> `[b]_n ∈ Z_n^* \ G` is at most `3(log n)²`.

This module owns the conditional hypothesis `DiscreteLog.BachGRH` as reusable primitive API. It is
data-free: both clauses are `Prop`-valued bounds, so the structure carries no concrete numbers and
no witness; it is never registered as an instance, since an unproved hypothesis must be supplied
explicitly. The concrete search data (least non-member, enumeration of candidates) is defined
explicitly below, and only its `Prop`-valued specification lemmas are deferred.

`Z_n^*` is the unit group `(ZMod n)ˣ`; `[a]_n` is `(a : ZMod n)`; `[a]_n ∈ Z_n^*` is
`IsUnit (a : ZMod n)`; the subgroup `G ≤ Z_n^*` acts on `Z_n` through the inclusion `(ZMod n)ˣ →*
ZMod n` (`ZMod.unitsMap`); the source's `G ⊊ Z_n^*` is recorded as `G ≠ ⊤`.

Statements only; every theorem-like proof body is `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The candidate predicate for the first Bach clause: `a` is a positive residue class mod `n`
that is a unit in `Z_n` (`[a]_n ∈ Z_n^*`) and does not lie in the subgroup `G ≤ Z_n^*` — the
source's `[a]_n ∈ Z_n^* \ G`. Membership of a unit residue in `G` is tested through the canonical
unit `h.unit` of its unit-hood proof, so no representative of the unit class is chosen. -/
def isUnitOutside (n : ℕ) (G : Subgroup (ZMod n)ˣ) (a : ℕ) : Prop :=
  0 < a ∧ ∃ h : IsUnit ((a : ZMod n)), h.unit ∉ G

/-- The candidate predicate for the second Bach clause: `b` is a positive residue class mod `n`
that is not a unit in `Z_n` (`[b]_n ∈ Z_n \ Z_n^*`). Such a class never lies in a subgroup
`G ≤ Z_n^*`, so the source's `[b]_n ∈ Z_n \ G` is this condition. -/
def isNonunit (n : ℕ) (b : ℕ) : Prop :=
  0 < b ∧ ¬ IsUnit ((b : ZMod n))

noncomputable instance (n : ℕ) (G : Subgroup (ZMod n)ˣ) : DecidablePred (isUnitOutside n G) :=
  fun a ↦ Classical.propDecidable (isUnitOutside n G a)

noncomputable instance (n : ℕ) : DecidablePred (isNonunit n) :=
  fun b ↦ Classical.propDecidable (isNonunit n b)

/-- Existence of a candidate for the first Bach clause: for a positive `n` and a proper subgroup
`G ≠ ⊤` of `Z_n^*`, some unit residue class lies outside `G`, so the source's least `a` exists.
For `n = 1` there is no proper subgroup of the trivial group, and the hypothesis `1 < n` holds in
the source setting (`n` is an odd modulus in §10.5's use). -/
theorem exists_isUnitOutside (n : ℕ) (hn : 1 < n) (G : Subgroup (ZMod n)ˣ) (hG : G ≠ ⊤) :
    ∃ a, isUnitOutside n G a :=
  sorry

/-- Existence of a candidate for the second Bach clause: for `1 < n` the class `[0]_n` is a
positive-index non-unit, so the source's least `b` exists. -/
theorem exists_isNonunit (n : ℕ) (hn : 1 < n) :
    ∃ b, isNonunit n b :=
  sorry

open Classical in
/-- Concrete data: the least positive integer `a` with `[a]_n ∈ Z_n^* \ G`, i.e. the least `a`
satisfying `isUnitOutside n G a`. This is the source's quantity in the first Bach clause; it is
`0` when no such class exists. -/
noncomputable def leastUnitOutside (n : ℕ) (G : Subgroup (ZMod n)ˣ) : ℕ :=
  if h : ∃ a, isUnitOutside n G a then
    @Nat.find (isUnitOutside n G) (fun _ ↦ propDecidable _) h
  else 0

open Classical in
/-- Concrete data: the least positive integer `b` with `[b]_n ∈ Z_n \ Z_n^*`, i.e. the least `b`
satisfying `isNonunit n b`; it is `0` when no such class exists. -/
noncomputable def leastNonunit (n : ℕ) : ℕ :=
  if h : ∃ b, isNonunit n b then
    @Nat.find (isNonunit n) (fun _ ↦ propDecidable _) h
  else 0

/-- Defining specification of the least non-member of a proper subgroup: for `1 < n` and `G ≠ ⊤`,
`leastUnitOutside n G` is positive, is a unit class outside `G`, and is minimal among all such
classes — the source's least positive integer `a` with `[a]_n ∈ Z_n^* \ G`. -/
theorem leastUnitOutside_spec (n : ℕ) (hn : 1 < n) (G : Subgroup (ZMod n)ˣ) (hG : G ≠ ⊤) :
    isUnitOutside n G (leastUnitOutside n G) ∧
      ∀ m, isUnitOutside n G m → leastUnitOutside n G ≤ m :=
  sorry

/-- Defining specification of the least non-unit class: for `1 < n`, `leastNonunit n` is positive,
is not a unit, and is minimal among all positive non-unit classes — the source's least positive
integer `b` with `[b]_n ∈ Z_n \ G`. -/
theorem leastNonunit_spec (n : ℕ) (hn : 1 < n) :
    isNonunit n (leastNonunit n) ∧ ∀ m, isNonunit n m → leastNonunit n ≤ m :=
  sorry

open Classical in
/-- Bach's bound under a generalized Riemann hypothesis for `Z_n^*` (source §10.5), first clause:
for every positive `n` and every subgroup `G ≤ Z_n^*` with `G ≠ ⊤`, the least positive integer `a`
with `[a]_n ∈ Z_n^* \ G` is at most `2(log n)²`. Data-free `Prop`-valued conditional hypothesis. -/
structure BachUnitBound : Prop where
  /-- The bound `leastUnitOutside n G ≤ 2(log n)²` for every `n` and every proper subgroup
  `G ≤ Z_n^*`. -/
  leastUnitOutside_le : ∀ (n : ℕ), 1 < n → ∀ (G : Subgroup (ZMod n)ˣ), G ≠ ⊤ →
    (leastUnitOutside n G : ℝ) ≤ 2 * (Real.log n) ^ 2

open Classical in
/-- Bach's bound under a generalized Riemann hypothesis for `Z_n` (source §10.5), second clause:
for every positive `n` and every subgroup `G ≤ Z_n^*` with `G ≠ ⊤`, the least positive integer `b`
with `[b]_n ∈ Z_n \ G` is at most `3(log n)²`. Data-free `Prop`-valued conditional hypothesis. -/
structure BachNonunitBound : Prop where
  /-- The bound `leastNonunit n ≤ 3(log n)²` for every `1 < n`. -/
  leastNonunit_le : ∀ (n : ℕ), 1 < n → (leastNonunit n : ℝ) ≤ 3 * (Real.log n) ^ 2

open Classical in
/-- The two clauses of Bach's result under a generalized Riemann hypothesis (source §10.5),
bundled in one named conditional hypothesis: the `2(log n)²` bound for least units outside a
proper subgroup of `Z_n^*` and the `3(log n)²` bound for least non-unit classes. -/
structure BachGeneralizedRiemannHypothesis : Prop where
  /-- First clause: least unit outside `G` is at most `2(log n)²`. -/
  unitBound : BachUnitBound
  /-- Second clause: least non-unit class is at most `3(log n)²`. -/
  nonunitBound : BachNonunitBound

open Classical in
/-- Companion constructor for `BachGeneralizedRiemannHypothesis`: builds the hypothesis from an
explicit proof of the first clause `leastUnitOutside n G ≤ 2(log n)²` and an explicit proof of the
second clause `leastNonunit n ≤ 3(log n)²`. -/
noncomputable def bachGeneralizedRiemannHypothesis
    (hUnit : ∀ (n : ℕ), 1 < n → ∀ (G : Subgroup (ZMod n)ˣ), G ≠ ⊤ →
      (leastUnitOutside n G : ℝ) ≤ 2 * (Real.log n) ^ 2)
    (hNonunit : ∀ (n : ℕ), 1 < n → (leastNonunit n : ℝ) ≤ 3 * (Real.log n) ^ 2) :
    BachGeneralizedRiemannHypothesis :=
  ⟨⟨hUnit⟩, ⟨hNonunit⟩⟩

/-- Spec bundle: a `BachGeneralizedRiemannHypothesis` is exactly an explicit pair of the two
§10.5 bounds. This is the constructor/projection equation of the companion `def`. -/
theorem bachGeneralizedRiemannHypothesis_spec
    (hUnit : ∀ (n : ℕ), 1 < n → ∀ (G : Subgroup (ZMod n)ˣ), G ≠ ⊤ →
      (leastUnitOutside n G : ℝ) ≤ 2 * (Real.log n) ^ 2)
    (hNonunit : ∀ (n : ℕ), 1 < n → (leastNonunit n : ℝ) ≤ 3 * (Real.log n) ^ 2) :
    (bachGeneralizedRiemannHypothesis hUnit hNonunit).unitBound.leastUnitOutside_le = hUnit ∧
      (bachGeneralizedRiemannHypothesis hUnit hNonunit).nonunitBound.leastNonunit_le =
        hNonunit :=
  sorry

/-- Recognition principle: the conditional hypothesis `BachGeneralizedRiemannHypothesis` holds if
and only if there is a proof of the first clause `leastUnitOutside n G ≤ 2(log n)²` and a proof of
the second clause `leastNonunit n ≤ 3(log n)²`. -/
theorem bachGeneralizedRiemannHypothesis_iff :
    BachGeneralizedRiemannHypothesis ↔
      (∀ (n : ℕ), 1 < n → ∀ (G : Subgroup (ZMod n)ˣ), G ≠ ⊤ →
        (leastUnitOutside n G : ℝ) ≤ 2 * (Real.log n) ^ 2) ∧
      (∀ (n : ℕ), 1 < n → (leastNonunit n : ℝ) ≤ 3 * (Real.log n) ^ 2) :=
  sorry

end DiscreteLog
