/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Exercise_1_3_15_ReducedFractions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_7_1_Digits
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_7_2
public import Mathlib.Data.Rat.Defs

/-!
# Exercise 4.7.1 (source §4.6.1): how many digits determine `z = s / t`?

Source passage (Shoup, §4.6.1, printed p.92):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 111.




## Formalization map

The item records a two-sided answer, so it is stated as atomic clauses rather than one conjunction:

* clause (1) is the qualitative "no" side: the number of distinct values `s / t` with
  `0 ≤ s < t ≤ M` is `Ω(M ^ 2)`, formalized as the constant-factor lower bound on the public count
  `Nat.fareyCount M` (Exercise 1.3.15). The side is deliberately *not* phrased as a per-`(M, k)`
  collision witness below `10 ^ k ≤ M ^ 2`, which is false for individual parameters
  (e.g. `M = 4`, `k = 1`).
* clause (2) is the "yes" side, stated with the source's literal threshold `10 ^ k > 2 * M ^ 2`:
  agreement of the truncations `⌊10 ^ k * s / t⌋ = highDigits s t k` (the source's `⌊10 ^ k z⌋`,
  equation (4.20)) forces `s / t = s' / t'`.
* clause (3) recovers the source's final phrase "Bob can efficiently compute it" by exposing the
  existing compute owner `RationalReconstruction.algorithm_4_7_2_correct` through a thin bridge.

The digit string `z₁, …, z_k` is the public integer `digitsValue s t k` of
`Ch4.Remark_4_7_1_Digits`, which for `s < t` is carried to the source's truncation
`⌊10 ^ k z⌋` through `digitsValue s t k = highDigits s t k`; clause (2) states the uniqueness claim
at that truncation layer `highDigits`, the observable the source's own analysis (equation (4.20))
uses. The counted set is the public `Nat.fareyCount` of `Ch1.Exercise_1_3_15_ReducedFractions`; no
owner is redefined here.
-/

public section

namespace RationalReconstruction

/-- Exercise 4.7.1 (1), the "no" side: if `10 ^ k` is much smaller than `M ^ 2`, the number `z` is
not even uniquely determined by its high-order digits, because there are `Ω(M ^ 2)` distinct
rational numbers of the form `s / t` with `0 ≤ s < t ≤ M` (Shoup Exercise 1.33). The count of those
values is the public `Nat.fareyCount M` of Exercise 1.3.15, and it is bounded below by the positive
constant fraction `M ^ 2 / 8` of `M ^ 2`. -/
theorem exercise_4_7_1_many_fractions (M : ℕ) (hM : 1 ≤ M) :
    M ^ 2 / 8 ≤ Nat.fareyCount M :=
  sorry

/-- If the digit alphabet supplies fewer prefixes than there are distinct
allowed fractions, two different fractions have the same first k digits. -/
theorem exercise_4_7_1_collision (M k : ℕ) (hk : 1 ≤ k)
    (hsmall : 10 ^ k < Nat.fareyCount M) :
    ∃ s t s' t' : ℕ, s < t ∧ t ≤ M ∧ s' < t' ∧ t' ≤ M ∧
      highDigits s t k = highDigits s' t' k ∧
      (s : ℚ) / t ≠ (s' : ℚ) / t' :=
  sorry

/-- Exercise 4.7.1 (2), the "yes" side: if Alice gives Bob enough high-order digits —
the source's literal threshold `10 ^ k > 2 * M ^ 2` — then `z` is uniquely determined by
`z₁, …, z_k`. Any fraction `s' / t'` with `0 ≤ s' < t' ≤ M` whose truncation `⌊10 ^ k * s' / t'⌋`
agrees with `⌊10 ^ k * s / t⌋ = highDigits s t k` (the source's `⌊10 ^ k z⌋`, equation (4.20)) must
equal `s / t`. This is the truncation agreement of the source's own analysis; the digit-string form
`z₁, …, z_k` is reached from it through `digitsValue s t k = highDigits s t k` for `s < t`, not
taken as the hypothesis. -/
theorem exercise_4_7_1_determined_by_enough_digits (M k s t s' t' : ℕ)
    (hk : 1 ≤ k) (hbig : 2 * M ^ 2 < 10 ^ k)
    (hlt : s < t) (hle : t ≤ M) (hlt' : s' < t') (hle' : t' ≤ M)
    (hagree : highDigits s t k = highDigits s' t' k) :
    (s : ℚ) / t = (s' : ℚ) / t' :=
  sorry

/-- With enough digits, the actual Euclidean reconstruction recovers s/t. -/
theorem exercise_4_7_1_recoverable (M k s t : ℕ)
    (hk : 1 ≤ k) (hst : s < t) (htM : t ≤ M) (hbig : 2 * M ^ 2 < 10 ^ k) :
    bobReconstruct M k (highDigits s t k) = some ((s : ℚ) / t) := by
  rw [← digitsValue_eq_highDigits hk hst]
  exact algorithm_4_7_2_correct M k s t hk hst htM hbig

end RationalReconstruction

-- Canonical owners reused by Exercise 4.7.1: the digit data of `z = s / t`, the count of
-- distinct bounded-denominator fractions, and the rational-reconstruction correctness theorem.
#check @highDigits
#check @digitsValue
#check @digits
#check @Nat.fareyCount
#check @Nat.mem_fareyFractions
#check @RationalReconstruction.algorithm_4_7_2_correct

-- The three Exercise 4.7.1 clauses just introduced.
#check @RationalReconstruction.exercise_4_7_1_many_fractions
#check @RationalReconstruction.exercise_4_7_1_determined_by_enough_digits
#check @RationalReconstruction.exercise_4_7_1_recoverable
