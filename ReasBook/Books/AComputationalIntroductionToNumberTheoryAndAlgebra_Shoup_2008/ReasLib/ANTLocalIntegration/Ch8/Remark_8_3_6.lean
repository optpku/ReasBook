/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_10
public import Mathlib.Probability.Independence.Basic

/-!
# Remark 8.3.6 — no hypothesis on the law of `Z` or on `σ` in the uniform-shift theorem

Source Remark 8.3.6 (following Theorem 8.13, formalized as `theorem_8_3_10_uniform_add_shift`
and `theorem_8_3_10_indepFun_add_shift`) observes that Theorem 8.13 assumes nothing about the
distribution of `Z` and nothing about the function `σ : U → G` beyond its being a function.

That hypothesis-independence is recorded below as the universally quantified form of the two
conclusions of Theorem 8.13: for every `Z : Ω → U` independent of the uniformly distributed
`W`, and every function `σ : U → G`, the variable `Y := W + σ ∘ Z` is uniform over `G` and
independent of `Z`. No measurability, injectivity, surjectivity, or homomorphism condition is
placed on `σ`, and no law is prescribed for `Z`.
-/

open MeasureTheory ProbabilityTheory

universe u v w

@[expose] public section

namespace ProbabilityTheory

/-- Remark 8.3.6 (1): at the hypotheses of Theorem 8.13, with no assumption on the law of
`Z : Ω → U` and no property required of `σ : U → G`, the shifted variable `Y := W + σ ∘ Z` is
uniformly distributed over the finite abelian group `G`. -/
theorem uniform_add_shift_arbitrary_source_uniform
    {G : Type v} [AddCommGroup G] [Fintype G] [Nonempty G] [MeasurableSpace G]
      [MeasurableSingletonClass G]
    {Ω : Type u} [MeasurableSpace Ω] {U : Type w} [Fintype U] [MeasurableSpace U]
      [DiscreteMeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → G}
    (hW : HasLaw W (PMF.uniformOfFintype G).toMeasure μ) :
    ∀ (Z : Ω → U), AEMeasurable Z μ → IndepFun W Z μ → ∀ σ : U → G,
      HasLaw (fun ω ↦ W ω + σ (Z ω)) (PMF.uniformOfFintype G).toMeasure μ := sorry

/-- Remark 8.3.6 (2): at the hypotheses of Theorem 8.13, with no assumption on the law of
`Z : Ω → U` and no property required of `σ : U → G`, the shifted variable `Y := W + σ ∘ Z` is
independent of `Z`. -/
theorem uniform_add_shift_arbitrary_source_indepFun
    {G : Type v} [AddCommGroup G] [Fintype G] [Nonempty G] [MeasurableSpace G]
      [MeasurableSingletonClass G]
    {Ω : Type u} [MeasurableSpace Ω] {U : Type w} [Fintype U] [MeasurableSpace U]
      [DiscreteMeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → G}
    (hW : HasLaw W (PMF.uniformOfFintype G).toMeasure μ) :
    ∀ (Z : Ω → U), AEMeasurable Z μ → IndepFun W Z μ → ∀ σ : U → G,
      IndepFun (fun ω ↦ W ω + σ (Z ω)) Z μ := sorry

end ProbabilityTheory

-- Remark 8.3.6 canonical reuse: the two conclusions above are the fixed-`Z`, fixed-`σ` clauses of
-- Theorem 8.3.10, and `IndepFun` itself carries no measurability hypothesis on its arguments.
#check @ProbabilityTheory.theorem_8_3_10_uniform_add_shift
#check @ProbabilityTheory.theorem_8_3_10_indepFun_add_shift
#check @ProbabilityTheory.IndepFun
