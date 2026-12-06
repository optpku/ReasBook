/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_3_4
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Exercise 5.3.6 (Shoup, Exercise 5.9)

Source (Shoup, §5.3, printed there as "Exercise 5.9"): the restricted Euler-type product over
the primes `2 < p ≤ x` satisfies `∏_{2 < p ≤ x} (1 - 2/p) = Θ(1/(log x)^2)` as `x → ∞`.

The concrete carrier `Nat.prodOneSubTwoOverPrime x` is the finite product of the factors
`1 - 2/p` over the canonical primes `p ≤ ⌊x⌋₊` with `p ≠ 2`; for real `x` tending to infinity this
is exactly the source's range `2 < p ≤ x` (`Nat.primesLE ⌊x⌋₊` is the chapter's real-indexed
reading of `p ≤ x`, and the only prime excluded by `p ≠ 2` below `2` is `2` itself). `Θ` is
`Asymptotics.IsTheta` along `Filter.atTop` on `ℝ`, matching Theorem 5.3.4.

No proof is written in this stage; every theorem body is `:= sorry`.
-/

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- Exercise 5.3.6 carrier: the source's `∏_{2 < p ≤ x} (1 - 2/p)`, spelled as the finite product
of the factors `1 - 2/(p : ℝ)` over the canonical primes `p ≤ ⌊x⌋₊` with `p ≠ 2`. The filter
`p ≠ 2` removes the prime `2`, realizing the lower bound `2 < p`. -/
noncomputable def prodOneSubTwoOverPrime (x : ℝ) : ℝ :=
  ∏ p ∈ (primesLE ⌊x⌋₊).filter (· ≠ 2), (1 - 2 / (p : ℝ))

/-- The defining unfolding of `Nat.prodOneSubTwoOverPrime`: it is the product of
`1 - 2/(p : ℝ)` over the primes `p ≤ ⌊x⌋₊` other than `2`. -/
theorem prodOneSubTwoOverPrime_def (x : ℝ) :
    prodOneSubTwoOverPrime x =
      ∏ p ∈ (primesLE ⌊x⌋₊).filter (· ≠ 2), (1 - 2 / (p : ℝ)) :=
  sorry

/-- Exercise 5.3.6: the product `∏_{2 < p ≤ x} (1 - 2/p)` over the primes `p` with `2 < p ≤ x`,
realized as `Nat.prodOneSubTwoOverPrime x`, is `Θ(1/(log x)^2)` along `x → ∞`. -/
theorem prodOneSubTwoOverPrime_isTheta_inv_log_sq :
    IsTheta atTop (fun x : ℝ ↦ prodOneSubTwoOverPrime x)
      (fun x : ℝ ↦ 1 / Real.log x ^ 2) :=
  sorry

/-- Upper-order half of Exercise 5.3.6: `∏_{2 < p ≤ x} (1 - 2/p)` is `O(1/(log x)^2)`, i.e.
bounded by a constant multiple of `1/(log x)^2` for all sufficiently large `x`. -/
theorem prodOneSubTwoOverPrime_isBigO_inv_log_sq :
    IsBigO atTop (fun x : ℝ ↦ prodOneSubTwoOverPrime x)
      (fun x : ℝ ↦ 1 / Real.log x ^ 2) :=
  sorry

/-- Lower-order half of Exercise 5.3.6: `1/(log x)^2` is `O(∏_{2 < p ≤ x} (1 - 2/p))`, the
direction asserting that the product is not asymptotically smaller than `1/(log x)^2`. -/
theorem inv_log_sq_isBigO_prodOneSubTwoOverPrime :
    IsBigO atTop (fun x : ℝ ↦ 1 / Real.log x ^ 2)
      (fun x : ℝ ↦ prodOneSubTwoOverPrime x) :=
  sorry

/-- Exercise 5.3.6 in explicit two-sided constant form: there are positive real constants
`c₁, c₂` with `c₁ * (1/(log x)^2) ≤ ∏_{2 < p ≤ x} (1 - 2/p) ≤ c₂ * (1/(log x)^2)` for all
sufficiently large `x`. This is the readable numeric reading of
`Nat.prodOneSubTwoOverPrime_isTheta_inv_log_sq`. -/
theorem prodOneSubTwoOverPrime_isBigOWith_inv_log_sq :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ x : ℝ in atTop,
        c₁ * (1 / Real.log x ^ 2) ≤ prodOneSubTwoOverPrime x ∧
          prodOneSubTwoOverPrime x ≤ c₂ * (1 / Real.log x ^ 2) :=
  sorry

/-- Bridge from Exercise 5.3.6 to Theorem 5.3.4: the restricted product factors as the Euler
product `∏_{p ≤ x} (1 - 1/p)` times the ratio product
`∏_{2 < p ≤ x} (1 - 2/p)/(1 - 1/p)`. -/
theorem prodOneSubTwoOverPrime_eq_prodOneSubPrimeReciprocal_mul (x : ℝ) :
    prodOneSubTwoOverPrime x = prodOneSubPrimeReciprocal x * (if 2 ≤ x then 2 else 1) *
      (∏ p ∈ (primesLE ⌊x⌋₊).filter (· ≠ 2),
        ((1 - 2 / (p : ℝ)) / (1 - 1 / (p : ℝ)))) :=
  sorry

end Nat
