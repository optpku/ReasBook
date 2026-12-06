/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_8_MertensConstant
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Topology.Basic

/-!
# Strengthened Mertens theorem: `∏_{p ≤ x} (1 - 1/p) ∼ B₁ / log x`

Shoup, Exercise 5.12 (item label `Exercise 5.3.9`). The chapter's concrete owners are
`Nat.prodOneSubPrimeReciprocal x` for the finite product over the primes `p ≤ ⌊x⌋₊` and the fixed
constant `Nat.mertensConstantB₁`, characterized by `Nat.mertensConstantB₁_spec` (the limit of
`log x · ∏_{p ≤ x} (1 - 1/p)`).

This module records the reusable asymptotic form together with its ratio-limit companion and the
eventual positivity of both sides, which are the side conditions needed to rewrite limits between
the product and `B₁ / log x`.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace Nat

/-- The Euler product and the rescaled Mertens constant have ratio tending to `1`: the ratio
`∏_{p ≤ x} (1 - 1/p) / (Nat.mertensConstantB₁ / log x)` tends to `1` along `x → ∞`. -/
theorem prodOneSubPrimeReciprocal_tendsto_mertensConstantB₁_div_log :
    Tendsto
      (fun x : ℝ ↦ prodOneSubPrimeReciprocal x / (mertensConstantB₁ / Real.log x))
      atTop (𝓝 1) :=
  sorry

/-- Strengthened Mertens theorem (asymptotic form): the Euler product `∏_{p ≤ x} (1 - 1/p)` is
asymptotically equivalent to `Nat.mertensConstantB₁ / log x` as `x → ∞`. -/
theorem prodOneSubPrimeReciprocal_isEquivalent_mertensConstantB₁_div_log :
    (fun x : ℝ ↦ prodOneSubPrimeReciprocal x) ~[atTop]
      (fun x : ℝ ↦ mertensConstantB₁ / Real.log x) :=
  sorry

/-- The Euler product is eventually nonzero, so it can appear in denominators of ratios. -/
theorem prodOneSubPrimeReciprocal_eventually_ne_zero :
    ∀ᶠ x : ℝ in atTop, prodOneSubPrimeReciprocal x ≠ 0 :=
  sorry

/-- The rescaling `Nat.mertensConstantB₁ / log x` is eventually nonzero. -/
theorem mertensConstantB₁_div_log_eventually_ne_zero :
    ∀ᶠ x : ℝ in atTop, mertensConstantB₁ / Real.log x ≠ 0 :=
  sorry

/-- The Euler product is eventually positive. -/
theorem prodOneSubPrimeReciprocal_eventually_pos :
    ∀ᶠ x : ℝ in atTop, 0 < prodOneSubPrimeReciprocal x :=
  sorry

/-- The rescaling `Nat.mertensConstantB₁ / log x` is eventually positive. -/
theorem mertensConstantB₁_div_log_eventually_pos :
    ∀ᶠ x : ℝ in atTop, 0 < mertensConstantB₁ / Real.log x :=
  sorry

end Nat
