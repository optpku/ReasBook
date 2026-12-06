/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1

/-!
# Computing the greatest common divisor by Euclid's algorithm

The introductory record names the gcd problem. The companion lemmas
record the two-division halving estimate and its linear division-count
consequence, as developed in the subsequent exercise.
-/

@[expose] public section

namespace EuclidSequence

/-- In two consecutive steps the Euclidean remainder at least halves. -/
theorem twoStep_mul_two_le {a b i : ℕ} (hb : 0 < b) (h : b ≤ a) (hi1 : 1 ≤ i)
    (hi : i < (seq a b h (remainder_two_zero_nonempty hb h)).stepCount) :
    (seq a b h (remainder_two_zero_nonempty hb h)).r (i + 1) * 2 ≤
      (seq a b h (remainder_two_zero_nonempty hb h)).r (i - 1) :=
  sorry

/-- At most twice the bit length of the smaller operand divisions are needed. -/
theorem stepCount_le_twice_nat_size {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    (seq a b h (remainder_two_zero_nonempty hb h)).stepCount ≤ 2 * Nat.size b :=
  sorry

end EuclidSequence
