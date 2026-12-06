/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_11_AdditiveSharing
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_11_Properties
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_10
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Example 8.3.11 — two-officer additive secret sharing

Source Example 8.26 (referencing Theorem 8.13 = Theorem 8.3.10). A launch code `Z : Ω → U` is
encoded by an injective `σ : U → G` into a finite abelian group `G`. The first officer holds the
uniformly distributed share `W : Ω → G`, the second holds `Y := W + σ ∘ Z`, and `W` is independent
of `Z`.

* (1) Individually, each share reveals no information about `Z`: `W` and `Y` are each independent
  of `Z`.
* (2) Collectively, the shares reconstruct `Z` as `σ⁻¹ (Y - W)`.

The concrete share and reconstruction data live in `Ch8/Example_8_3_11_AdditiveSharing.lean`, the
reusable security/recovery statements in `Ch8/Example_8_3_11_Properties.lean`.
-/

open MeasureTheory ProbabilityTheory

universe u v w

@[expose] public section

namespace ProbabilityTheory

namespace SecretSharing

/-- Example 8.3.11 (1): the share `W` held by the first officer is independent of the launch code
`Z`, so `W` reveals no information about `Z`. -/
theorem example_8_3_11_firstShare_indep_secret
    {G : Type v} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {Ω : Type u} [MeasurableSpace Ω]
    {U : Type w} [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    {μ : Measure Ω} {W : Ω → G} {Z : Ω → U} (hWZ : IndepFun W Z μ) :
    IndepFun (share₁ W) Z μ := sorry

/-- Example 8.3.11 (1): the share `Y = W + σ ∘ Z` held by the second officer is independent of the
launch code `Z`, so `Y` reveals no information about `Z`. -/
theorem example_8_3_11_secondShare_indep_secret
    {G : Type v} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {Ω : Type u} [MeasurableSpace Ω]
    {U : Type w} [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    {μ : Measure Ω} {W : Ω → G} {Z : Ω → U} {σ : U → G}
    (hW : HasLaw W (PMF.uniformOfFintype G).toMeasure μ) (hWZ : IndepFun W Z μ)
    (hZ : AEMeasurable Z μ) :
    IndepFun (share₂ σ W Z) Z μ := sorry

/-- Example 8.3.11 (2): combining both shares reconstructs the launch code, since the injective
encoding `σ` satisfies `Z = σ⁻¹ (Y - W)` with `Y := W + σ ∘ Z`. -/
theorem example_8_3_11_recover
    {G : Type v} [AddCommGroup G]
    {Ω : Type u} {U : Type w} [Nonempty U]
    {σ : U → G} {W : Ω → G} {Z : Ω → U} (hσ : Function.Injective σ) :
    secretFromShares σ W (share₂ σ W Z) = Z := sorry

end SecretSharing

end ProbabilityTheory
