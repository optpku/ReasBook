/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_10_Asymptotics

/-!
# Exercise 5.3.10 (Shoup, Exercise 5.13)

Source: for some fixed constant `B₂`,
`∏_{2 < p ≤ x} (1 - 2/p) ∼ B₂ / (log x)^2` as `x → ∞`. This strengthens Exercise 5.3.6
(Shoup Exercise 5.9), whose `Θ(1/(log x)^2)` conclusion does not by itself supply the limit.

The product carrier is `Nat.prodOneSubTwoOverPrime` (owned by `Ch5/Exercise_5_3_6.lean`, with
`Nat.prodOneSubTwoOverPrime_def` exposing the range `2 < p ≤ x`). The named constant
`Nat.mertensConstantB₂` is the concrete limit of
`(log x)^2 · ∏_{2 < p ≤ x} (1 - 2/p)`, whose
`Nat.mertensConstantB₂_spec` records its asymptotic property and whose
`Nat.prodOneSubTwoOverPrime_tendsto_mertensConstantB₂_div_log_sq` its ratio reading.
-/

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- Exercise 5.3.10 (source: Exercise 5.13): there is a fixed real constant `B₂` such that the
restricted product `∏_{2 < p ≤ x} (1 - 2/p)` over the primes `p ≤ ⌊x⌋₊` with `p ≠ 2`
(`Nat.prodOneSubTwoOverPrime_def`), is asymptotically equivalent to `B₂ / (log x)^2` as
`x → ∞`. The printed approximation
`B₂ ≈ 0.832429065662` is not required by the source and is not asserted. -/
theorem exists_prodOneSubTwoOverPrime_isEquivalent_div_log_sq :
    ∃ B₂ : ℝ, 0 < B₂ ∧ (fun x : ℝ ↦ prodOneSubTwoOverPrime x) ~[atTop]
      (fun x : ℝ ↦ B₂ / Real.log x ^ 2) :=
  sorry

/-- Concrete witness for the source statement: the explicit constant `Nat.mertensConstantB₂` (whose
identifying property is `Nat.mertensConstantB₂_spec`) realizes
`∏_{2 < p ≤ x}(1 - 2/p) ∼ B₂/(log x)^2`, so downstream users need not choose a witness. -/
theorem prodOneSubTwoOverPrime_isEquivalent_mertensConstantB₂ :
    (fun x : ℝ ↦ prodOneSubTwoOverPrime x) ~[atTop]
      (fun x : ℝ ↦ mertensConstantB₂ / Real.log x ^ 2) :=
  sorry

end Nat
