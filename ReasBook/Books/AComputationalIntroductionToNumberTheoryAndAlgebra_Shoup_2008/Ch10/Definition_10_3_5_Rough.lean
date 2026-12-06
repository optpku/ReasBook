/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_6_RoughCount
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Real.Basic

/-!
# `y`-rough positive integers and the rough count `R(x, y)`

Source (Shoup, §10.3, Definition 10.3.5): for a real number `y ≥ 0`, a positive integer is
*`y`-rough* if it is not divisible by any prime `p` up to `y` (i.e. `p ≤ y`). For real numbers
`x ≥ 0` and `y ≥ 0`, `R(x, y)` is the number of `y`-rough positive integers up to `x`.

This module owns the reusable primitive layers of that definition. The predicate
`Ch10.IsRough y n` states that the positive integer `n` has no prime divisor `p ≤ y`, and the
concrete count `Ch10.roughNumberCount x y` is the explicit cardinality of the `y`-rough integers in
`[1, x]`, so that `1` counts as `y`-rough for every `y` (matching the source's convention that
`1` is `s`-rough). Both are integer-indexed primitives: the real-variable count `R(x, y)` is the
thin specialization `Ch10.roughNumberCountReal` in the source-facing target
`Ch10.Definition_10_3_5`, which imports this module.

The two semantic gaps to mathlib's `Nat.roughNumbersUpTo` are made explicit by the bridge
`Ch10.roughNumberCount_eq_roughNumbersUpTo`: mathlib's `k`-rough Finset uses prime factors `p < k`
(primes `≤ k - 1`, excluding `1`), whereas the source uses primes `p ≤ y` and includes `1`,
so the source's `y`-rough set agrees with `Nat.roughNumbersUpTo x (y + 1)` after deleting `1`.
-/

@[expose] public section

namespace Ch10

/-- A positive integer `n` is `y`-rough if it is not divisible by any prime `p ≤ y`, i.e.
`n ≠ 0 ∧ ∀ p, p.Prime → p ≤ y → ¬ p ∣ n`. This is Shoup's Definition 10.3.5
predicate; in particular `1` is `y`-rough for every `y` because `p ∤ 1` for every prime `p`. -/
def IsRough (y n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p ∈ Nat.primesLE y, Nat.Prime p → ¬ p ∣ n

instance (y n : ℕ) : Decidable (IsRough y n) :=
  inferInstanceAs (Decidable (n ≠ 0 ∧ ∀ p ∈ Nat.primesLE y, Nat.Prime p → ¬ p ∣ n))

/-- Characterization of the `y`-rough predicate: `n` is `y`-rough exactly when `n` is nonzero and
admits no prime divisor `p ≤ y`. -/
theorem IsRough_iff {y n : ℕ} :
    IsRough y n ↔ n ≠ 0 ∧ ∀ p, p.Prime → p ≤ y → ¬ p ∣ n :=
  sorry

/-- The rough count `R(x, y)`: the number of `y`-rough positive integers up to `x`, computed as the
explicit cardinality `((Finset.Icc 1 x).filter (fun n ↦ IsRough y n)).card`. The interval starts
at `1`, so `1` is counted whenever `1 ≤ x`, matching the source's convention that `1` is
`y`-rough. -/
def roughNumberCount (x y : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun n ↦ IsRough y n).card

/-- The rough count is bounded by the size of the counting interval: `roughNumberCount x y ≤ x`,
since it counts the `y`-rough elements of `[1, x]`. -/
theorem roughNumberCount_le (x y : ℕ) :
    roughNumberCount x y ≤ x :=
  sorry

/-- Monotonicity in the upper bound: enlarging the counting range can only add `y`-rough integers,
so `roughNumberCount x y ≤ roughNumberCount x' y` for `x ≤ x'`. -/
theorem roughNumberCount_mono {x x' y : ℕ} (h : x ≤ x') :
    roughNumberCount x y ≤ roughNumberCount x' y :=
  sorry

/-- Antitonicity in the roughness bound: raising the bound `y` can only remove `y`-rough integers,
so `roughNumberCount x y' ≤ roughNumberCount x y` for `y ≤ y'`. -/
theorem roughNumberCount_anti {x y y' : ℕ} (h : y ≤ y') :
    roughNumberCount x y' ≤ roughNumberCount x y :=
  sorry

/-- Bridge to the existing project datum `Ch10.roughCount`: for `m ≥ 2` the source's `R(m, s)`
exceeds the count `Ch10.roughCount m s` of the integers in `[2, m]` by exactly `1`, because the
source counts `1` as `s`-rough while `Ch10.roughCount` starts at `2`. -/
theorem roughNumberCount_eq_roughCount_add_one {m s : ℕ} (hm : 2 ≤ m) :
    roughNumberCount m s = Ch10.roughCount m s + 1 :=
  sorry

/-- Bridge to mathlib's rough-number Finset: the source's `y`-rough integers in `[1, x]` are exactly
`Nat.roughNumbersUpTo x (y + 1)` with `1` deleted. The index shift `y ↦ y + 1` reflects mathlib's
`p < k` convention versus the source's primes `p ≤ y`, and the deletion of `1`
reflects that mathlib's `Nat.roughNumbersUpTo` excludes `1` while the source's `R` counts it. -/
theorem roughNumberCount_eq_roughNumbersUpTo (x y : ℕ) :
    (Finset.Icc 1 x).filter (fun n ↦ IsRough y n) = (Nat.roughNumbersUpTo x (y + 1)).erase 1 :=
  sorry

end Ch10
