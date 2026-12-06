/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_5_1_RPSetup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_4_FirstIteration
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The conditional expectation `E[K₁ | C₁]` of the first Miller–Rabin round count

Source (Shoup, §10.3.1, Definition 10.3.2): during the first iteration of Algorithm RP the round
count `K₁ = millerRabinRounds k (N₁ ω) (αs ω)` is the (capped) number of Miller–Rabin tests actually
performed, and `C₁` is the event that `N₁` is composite. This module owns the reusable observable
`E[K₁ | C₁]` as the conditional integral of `K₁` with respect to `ProbabilityTheory.cond S.P S.C₁`,
following the conditional-expectation convention of `Ch10.Proposition_10_3_1`.

`K₁` is not geometric, since it never exceeds `k`; the tail-sum bridge
`condMRRounds_eq_tsum_tail` records the source's corresponding identity
`E[K₁ | C₁] = Σ_{i ≥ 1} P[K₁ ≥ i | C₁]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

universe u

namespace Ch10

variable {Ω : Type u} [MeasurableSpace Ω]

/-- `E[K₁ | C₁]`: the expected number of Miller–Rabin tests actually performed in the first
iteration of Algorithm RP, conditioned on the composite event `C₁`, i.e. the conditional integral
of `K₁` under `ProbabilityTheory.cond S.P S.C₁`, read as a real number. -/
noncomputable def condMRRounds (S : RPSetup Ω) (k s : ℕ)
    (αs : ∀ ω : Ω, Fin k → ZMod (S.N₁ ω)) : ℝ :=
  (∫⁻ ω, (millerRabinRounds k (S.N₁ ω) (αs ω) : ℝ≥0∞) ∂ProbabilityTheory.cond S.P S.C₁).toReal

/-- Unfolding of `E[K₁ | C₁]` as the conditional integral `∫⁻ K₁ ∂cond S.P S.C₁` of the concrete
round count `K₁`. -/
theorem condMRRounds_eq_def (S : RPSetup Ω) (k s : ℕ)
    (αs : ∀ ω : Ω, Fin k → ZMod (S.N₁ ω)) :
    condMRRounds S k s αs =
      (∫⁻ ω, (millerRabinRounds k (S.N₁ ω) (αs ω) : ℝ≥0∞) ∂
        ProbabilityTheory.cond S.P S.C₁).toReal :=
  rfl

/-- The conditional expectation `E[K₁ | C₁]` is nonnegative: it is the conditional expectation of
the `ℕ`-valued round count, read as a real number. -/
theorem condMRRounds_nonneg (S : RPSetup Ω) (k s : ℕ)
    (αs : ∀ ω : Ω, Fin k → ZMod (S.N₁ ω)) : 0 ≤ condMRRounds S k s αs :=
  ENNReal.toReal_nonneg

/-- For a measurable round count the expectation sums the tails at positive integers. -/
theorem condMRRounds_eq_tsum_tail (S : RPSetup Ω) (k s : ℕ)
    (αs : ∀ ω : Ω, Fin k → ZMod (S.N₁ ω))
    (hα : Measurable fun ω ↦ millerRabinRounds k (S.N₁ ω) (αs ω)) :
    condMRRounds S k s αs =
      ∑' i : ℕ,
        ((ProbabilityTheory.cond S.P S.C₁) {ω |
          (millerRabinRounds k (S.N₁ ω) (αs ω) : ℝ) ≥ (i + 1 : ℝ)}).toReal :=
  sorry

end Ch10

end
