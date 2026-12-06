/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1

/-!
# Remark 5.10.1: attribution of Theorem 5.19 and Theorem 5.15

Source Remark 5.10.1 (chapter 5, §5.6 "Notes"). The item is a purely bibliographic note and
asserts no mathematical statement of its own:

* the explicit estimates for `π`, `pₙ`, `ϑ`, `∑ 1/p` and `∏ (1 - 1/p)` of Theorem 5.19,
  together with the estimates for the constants `A`, `B₁` and `B₂` mentioned in that theorem
  and in Exercises 5.11, 5.12 and 5.13, are attributed to Rosser and Schoenfeld [83];
* the prime-number-theorem error estimate of Theorem 5.15 is attributed to Walfisz [102].

The mathematics of Theorem 5.19 is formalized under the item label "Theorem 5.7.1"
(`Ch5/Theorem_5_7_1.lean`), with `A` and `B₁` owned as `Nat.mertensConstantA` and
`Nat.mertensConstantB₁`; Theorem 5.15 is formalized as
`Nat.primeCountingReal_eq_logarithmicIntegral_add_isBigO` (`Ch5/Theorem_5_6_1.lean`).
The constants `B₂` and Exercises 5.11–5.13 are separate items of this chapter and are not
restated here.

Authorship and provenance are not encoded as mathematics: this file introduces no declaration,
only the labelled checks of the existing owners the remark refers to.
-/

public section

-- Remark 5.10.1: Theorem 5.19 (item "Theorem 5.7.1") and the estimates for `A`, `B₁`, `B₂` in
-- it and in Exercises 5.11–5.13 are due to Rosser and Schoenfeld [83]; Theorem 5.15 (item
-- "Theorem 5.6.1") is due to Walfisz [102]. No mathematical proposition is asserted; the checks
-- record the existing formalized owners.
#check (Nat.primeCountingReal : ℝ → ℕ)
#check Nat.primeCountingReal_explicit_bounds
#check Nat.nthPrimeOneIndexed_explicit_bounds
#check Chebyshev.theta_explicit_bounds
#check Nat.sumPrimeReciprocals_explicit_bounds
#check Nat.prodOneSubPrimeReciprocal_explicit_bounds
#check Nat.mertensConstantA
#check Nat.mertensConstantA_spec
#check Nat.mertensConstantB₁
#check Nat.mertensConstantB₁_spec
#check Nat.primeCountingReal_eq_logarithmicIntegral_add_isBigO
