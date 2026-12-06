/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_1_SophieGermainConstant
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_9_Asymptotics
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_10_Asymptotics
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_6
public import Mathlib.Topology.Basic

/-!
# Exercise 5.9.5: `2C = B₂ / B₁²`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Exercise 5.28 (item label "Exercise 5.9.5"): the constant `C` of Conjecture 5.24 (item
label "Conjecture 5.9.1", owner `Nat.sophieGermainConstant`) satisfies `2C = B₂ / B₁²`, where `B₁`
is the constant of Exercise 5.12 (item label "Exercise 5.3.9", owner `Nat.mertensConstantB₁`) and
`B₂` that of Exercise 5.13 (item label "Exercise 5.3.10", owner `Nat.mertensConstantB₂`).

The identity is the cross-item bridge between the three concrete constant owners; it is not a new
definition. The product-level factorization lemma
`Nat.prodOneSubPrimeReciprocal_sq_eq_correction_mul_prodOneSubTwoOverPrime` records where the
relation comes from: `(1 - 1/p)^2 = (p - 1)/p · (1 - 2/p) · p/(p - 1)` for every prime `p > 2`,
and the correction product over the primes `2 < p ≤ x` tends to `1`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Nat

/-- Exercise 5.9.5: the constant `C = Nat.sophieGermainConstant` of Conjecture 5.24 satisfies
`2 * C = B₂ / B₁ ^ 2`, where `B₁ = Nat.mertensConstantB₁` (Exercise 5.12) and
`B₂ = Nat.mertensConstantB₂` (Exercise 5.13). -/
theorem sophieGermainConstant_mul_two_eq_mertensRatio :
    2 * sophieGermainConstant = mertensConstantB₂ / mertensConstantB₁ ^ 2 :=
  sorry

/-- Exercise 5.9.5, solved for `C`: `C = B₂ / (2 * B₁ ^ 2)`. -/
theorem sophieGermainConstant_eq_mertensRatio_div_two :
    sophieGermainConstant = mertensConstantB₂ / (2 * mertensConstantB₁ ^ 2) :=
  sorry

/-- Exercise 5.9.5 in normalized form: if `s₁` and `s₂` are other characterizations of the
Mertens constants `B₁` and `B₂`, then `2C = s₂ / s₁ ^ 2`. -/
theorem sophieGermainConstant_mul_two_eq_of_normalized (s₁ s₂ : ℝ)
    (hs₁ : mertensConstantB₁ = s₁) (hs₂ : mertensConstantB₂ = s₂) :
    2 * sophieGermainConstant = s₂ / s₁ ^ 2 :=
  sorry

/-- Companion to Exercise 5.9.5: the Mertens constant `B₁` is positive, so `B₁ ^ 2` is a nonzero
denominator in the ratio `B₂ / B₁ ^ 2`. -/
theorem mertensConstantB₁_pos : 0 < mertensConstantB₁ :=
  sorry

theorem prodOneSubTwoOverPrime_eq_four_mul_correction (x : ℝ) (hx : 2 ≤ x) :
    prodOneSubTwoOverPrime x =
      4 * prodOneSubPrimeReciprocal x ^ 2 * correctionProduct x := by
  sorry

end Nat
