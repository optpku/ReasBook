/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_1_3_PrimeReciprocalLogSum
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic

@[expose] public section

open Filter Asymptotics Topology

namespace Nat

/-- The normalized product over the odd primes, with the first-order terms canceled. -/
noncomputable def correctionProduct (x : ℝ) : ℝ :=
  ∏ p ∈ (primesLE ⌊x⌋₊).filter (· ≠ 2),
    (1 - 2 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2

noncomputable def correctionProductConstant : ℝ :=
  limUnder atTop correctionProduct

theorem correctionProduct_limit : Tendsto correctionProduct atTop (𝓝 correctionProductConstant) ∧
    0 < correctionProductConstant := by
  sorry

noncomputable def mertensConstantB₂ : ℝ :=
  limUnder atTop (fun x : ℝ ↦ Real.log x ^ 2 * prodOneSubTwoOverPrime x)

theorem mertensConstantB₂_def :
    mertensConstantB₂ =
      limUnder atTop (fun x : ℝ ↦ Real.log x ^ 2 * prodOneSubTwoOverPrime x) :=
  rfl

theorem tendsto_log_sq_mul_prodOneSubTwoOverPrime :
    Tendsto (fun x : ℝ ↦ Real.log x ^ 2 * prodOneSubTwoOverPrime x)
      atTop (𝓝 mertensConstantB₂) := by
  sorry

theorem mertensConstantB₂_spec :
    (fun x : ℝ ↦ prodOneSubTwoOverPrime x) ~[atTop]
      (fun x : ℝ ↦ mertensConstantB₂ / Real.log x ^ 2) :=
  sorry

/-- Uniqueness: the constant `B₂` is determined by the asymptotic equivalence
`∏_{2 < p ≤ x} (1 - 2/p) ∼ b / (log x)^2`. -/
theorem mertensConstantB₂_eq_of_isEquivalent {b : ℝ}
    (h : (fun x : ℝ ↦ prodOneSubTwoOverPrime x) ~[atTop]
      (fun x : ℝ ↦ b / Real.log x ^ 2)) :
    mertensConstantB₂ = b :=
  sorry

/-- The comparison function `Nat.mertensConstantB₂ / (log x)^2` is eventually positive, so the
ratio reading of the source's `∼` needs no extra hypothesis. -/
theorem mertensConstantB₂_div_log_sq_eventually_pos :
    ∀ᶠ x : ℝ in atTop, 0 < mertensConstantB₂ / Real.log x ^ 2 :=
  sorry

/-- Ratio-limit form of the source equivalence: the ratio of `∏_{2 < p ≤ x} (1 - 2/p)` to
`Nat.mertensConstantB₂ / (log x)^2` tends to `1`. -/
theorem prodOneSubTwoOverPrime_tendsto_mertensConstantB₂_div_log_sq :
    Tendsto
      (fun x : ℝ ↦ prodOneSubTwoOverPrime x / (mertensConstantB₂ / Real.log x ^ 2))
      atTop (𝓝 1) :=
  sorry

end Nat
