/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Real.Basic

/-!
# Exercise 8.1.3 — counting integers in `{1, …, m}` divisible by 4, 5, or 6

Source (Shoup §8.1, `EXERCISE 8.3`): for a positive integer `m`, let `α(m)` be the probability
that a number chosen at random from `{1, …, m}` is divisible by either `4`, `5`, or `6`.

This module is the reusable counting foundation of that item. The source's numerator, the number of
`k ∈ {1, …, m}` with `4 ∣ k ∨ 5 ∣ k ∨ 6 ∣ k`, is the explicit `ℕ`-valued datum
`Nat.divisibleCount m` (the `.card` of an explicitly filtered `Finset.Icc`), and the source's
probability `α(m)` is the explicit finite average `Nat.visibleDivisibleCount m`, the ratio of that
count to `m`. The characteristic predicate `Nat.DivisibleByFourFiveSix` is periodic with period `60`
(the joint period of the three moduli), which is what makes the count rest on a fixed residue block
and yields the `28/60 = 14/30` limiting density surfaced in the target file's labeled entries.
-/

open Asymptotics Filter Finset

@[expose] public section

namespace Nat

/-- The source's membership predicate: `k` is divisible by either `4`, `5`, or `6`. -/
def DivisibleByFourFiveSix (k : ℕ) : Prop :=
  4 ∣ k ∨ 5 ∣ k ∨ 6 ∣ k

/-- Decidability of the characteristic predicate `Nat.DivisibleByFourFiveSix`, inherited from the
decidable divisibility of `ℕ`; this is the canonical instance that lets `Finset.filter` and
`Nat.count` enumerate the qualifying integers. -/
instance : DecidablePred DivisibleByFourFiveSix := fun k =>
  inferInstanceAs (Decidable (4 ∣ k ∨ 5 ∣ k ∨ 6 ∣ k))

/-- The source's numerator: the number of integers in `{1, …, m}` that are divisible by either
`4`, `5`, or `6`, realized concretely as the cardinality of the filtered interval
`{k ∈ Icc 1 m | Nat.DivisibleByFourFiveSix k}`. This is explicit non-Prop data in `ℕ`. -/
noncomputable def divisibleCount (m : ℕ) : ℕ :=
  #{k ∈ Finset.Icc 1 m | DivisibleByFourFiveSix k}

/-- Defining-formula bridge for `Nat.divisibleCount`: it is the cardinality of the explicitly
filtered interval `{k ∈ Icc 1 m | 4 ∣ k ∨ 5 ∣ k ∨ 6 ∣ k}`. -/
theorem divisibleCount_eq_card_filter (m : ℕ) :
    divisibleCount m = #{k ∈ Finset.Icc 1 m | 4 ∣ k ∨ 5 ∣ k ∨ 6 ∣ k} :=
  rfl

/-- Side-condition lemma for the ratio `Nat.divisibleCount m / m`: the count over `{1, …, m}` never
exceeds the size of that interval, so `Nat.visibleDivisibleCount m ≤ 1` for `m ≥ 1`. -/
theorem divisibleCount_le (m : ℕ) : divisibleCount m ≤ m :=
  sorry

/-- Block-decomposition formula for the count: the interval `{1, …, m}` splits into `m / 60` full
residue blocks of length `60` together with a remainder block of length `m % 60`. Each full block
contains the same number `28` of qualifying integers, namely the joint period count of `4`, `5`, and
`6` over `{1, …, 60}` (so `28/60 = 14/30` is the limiting density), and the remainder block is the
explicitly filtered interval `{k ∈ Icc 1 (m % 60) | Nat.DivisibleByFourFiveSix k}`, whose size is
the remainder count `Nat.count Nat.DivisibleByFourFiveSix (m % 60)`. This is the concrete
exact-count skeleton underlying the source's "exact formula for `α(m)`". -/
theorem divisibleCount_eq_blocks (m : ℕ) :
    divisibleCount m =
      (m / 60) * 28 + #{k ∈ Finset.Icc 1 (m % 60) | DivisibleByFourFiveSix k} :=
  sorry

/-- Bridge to mathlib's periodic-count API: the characteristic predicate
`Nat.DivisibleByFourFiveSix` is periodic with period `60`, the joint period of `4`, `5`, and `6`.
This is what lets `Nat.filter_Ico_card_eq_of_periodic` recognize each residue block as having the
same size. -/
theorem divisibleCount_isPeriodicMod60 : Function.Periodic DivisibleByFourFiveSix 60 :=
  sorry

/-- The source's probability `α(m)`: the fraction of `{1, …, m}` consisting of the integers
divisible by either `4`, `5`, or `6`, realized concretely as the finite average `m⁻¹ · count`. This
is explicit real-valued (non-Prop) data; the positivity side condition `m ≥ 1` is carried on the
theorems that use it. -/
noncomputable def visibleDivisibleCount (m : ℕ) : ℝ :=
  (divisibleCount m : ℝ) / m

/-- Defining-formula bridge for `Nat.visibleDivisibleCount`: it is the finite average
`(divisibleCount m : ℝ) / m`. -/
theorem visibleDivisibleCount_eq_div (m : ℕ) :
    visibleDivisibleCount m = (divisibleCount m : ℝ) / m :=
  rfl

/-- Exercise 8.1.3, explicit-constant certificate: the source's `α(m) = 14/30 + O(1/m)` in
certificate form. There is a real constant `C` with
`‖α(m) - 14/30‖ ≤ C * ‖1/m‖` for all sufficiently large `m`, where `α(m)` is the finite average
`Nat.visibleDivisibleCount m`. -/
theorem visibleDivisibleCount_isBigOWith :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ m : ℕ in atTop, ‖visibleDivisibleCount m - (14 : ℝ) / 30‖ ≤ C * ‖(1 / (m : ℝ))‖ :=
  sorry

/-- Exercise 8.1.3, rate form: `α(m) - 14/30 = O(1/m)`, i.e.
`(fun m ↦ Nat.visibleDivisibleCount m - 14/30) =O[atTop] (fun m ↦ 1/(m:ℝ))`. This is the source's
`α(m) = 14/30 + O(1/m)`. -/
theorem visibleDivisibleCount_isBigO :
    (fun m : ℕ ↦ visibleDivisibleCount m - (14 : ℝ) / 30) =O[atTop]
      (fun m : ℕ ↦ (1 / (m : ℝ))) :=
  sorry

end Nat
