/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Exercise_1_3_15_ReducedFractions

/-!
# Exercise 1.3.15: the coprime-pair count and the reduced-fraction count

For a positive integer `n`, let `C_n` denote the number of pairs of integers `(a, b)` with
`a, b ∈ {1, …, n}` and `gcd (a, b) = 1`, and let `F_n` be the number of distinct rational numbers
`a / b` with `0 ≤ a < b ≤ n`.

The concrete counts `C_n` and `F_n` are the computable data `Nat.coprimePairCount` and
`Nat.fareyCount` owned by `Ch1/Exercise_1_3_15_ReducedFractions.lean`. This file states the two
claims of the exercise over them:

* (a) `F_n = (C_n + 1) / 2`;
* (b) `C_n ≥ n ^ 2 / 4`, stated in `ℚ` since `n ^ 2 / 4` need not be an integer.

The proof hint of (b), namely the intermediate estimate
`C_n ≥ n ^ 2 * (1 - ∑_{d ≥ 2} 1 / d ^ 2)` together with `∑_{d ≥ 2} 1 / d ^ 2 ≤ 3 / 4`, is proof
guidance rather than part of the claimed conclusions, so it is not part of the statement surface.
-/

public section

namespace Nat

/-- Exercise 1.3.15 (1): for a positive integer `n`, if `C_n` is the number of pairs `(a, b)` with
`a, b ∈ {1, …, n}` and `gcd (a, b) = 1` (here `coprimePairCount n`) and `F_n` is the number of
distinct rational numbers `a / b` with `0 ≤ a < b ≤ n` (here `fareyCount n`), then
`F_n = (C_n + 1) / 2`. -/
theorem fareyCount_eq_coprimePairCount_add_one_div_two {n : ℕ} (hn : 0 < n) :
    fareyCount n = (coprimePairCount n + 1) / 2 := sorry

/-- Exercise 1.3.15 (2): for a positive integer `n`, the number `C_n` of pairs `(a, b)` with
`a, b ∈ {1, …, n}` and `gcd (a, b) = 1` satisfies `C_n ≥ n ^ 2 / 4`. The bound is stated in `ℚ`,
the exact field of the quantities involved. -/
theorem sq_div_four_le_coprimePairCount {n : ℕ} (hn : 0 < n) :
    (n : ℚ) ^ 2 / 4 ≤ (coprimePairCount n : ℚ) := sorry

end Nat

end

-- Canonical mathlib anchors behind the two counts: the totative count of a single modulus and the
-- shifted `Finset.Ico` form, the uniqueness-of-image-counting principle underlying `F_n`, the
-- symmetry of coprimality used for the `2 *` in the summatory-totient identity, and the value
-- `φ 1 = 1` contributing the fraction `0 / 1`.
#check Nat.totient_eq_card_coprime
#check Nat.filter_coprime_Ico_eq_totient
#check Finset.card_image_of_injOn
#check Nat.coprime_comm
#check Nat.totient_one
