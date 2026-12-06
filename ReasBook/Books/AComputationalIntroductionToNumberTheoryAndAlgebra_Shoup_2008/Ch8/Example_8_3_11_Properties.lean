/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_11_AdditiveSharing
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_10
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw

/-!
# Two-share additive secret sharing: security and recovery

Independence and correctness statements for the two-officer additive scheme of Example 8.3.11.
The second-share independence is Theorem 8.3.10 (2) applied to `σ`; the first-share independence
needs only the independence of `W` and `Z`; recovery is the left-inverse computation
`Z = σ⁻¹ (Y - W)`.
-/

open MeasureTheory ProbabilityTheory

universe u v w

@[expose] public section

namespace ProbabilityTheory

namespace SecretSharing

section Independence

variable {G : Type v} [AddCommGroup G] [Fintype G]
variable [MeasurableSpace G] [MeasurableSingletonClass G]
variable {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type w} [Fintype U] [MeasurableSpace U] [DiscreteMeasurableSpace U]
variable {μ : Measure Ω} {W : Ω → G} {Z : Ω → U} {σ : U → G}

/-- The first share `W` is independent of the launch code `Z`, so `W` reveals no information
about `Z`. -/
theorem share₁_indep_secret (hWZ : IndepFun W Z μ) : IndepFun (share₁ W) Z μ := sorry

/-- The second share `Y = W + σ ∘ Z` is independent of the launch code `Z`, so `Y` reveals no
information about `Z`; this is Theorem 8.3.10 (2) for the named share `share₂`. -/
theorem share₂_indep_secret
    (hW : HasLaw W (PMF.uniformOfFintype G).toMeasure μ) (hWZ : IndepFun W Z μ)
    (hZ : AEMeasurable Z μ) :
    IndepFun (share₂ σ W Z) Z μ := sorry

end Independence

section Recovery

variable {G : Type v} [AddCommGroup G]
variable {Ω : Type u}
variable {U : Type w} [Nonempty U]
variable {σ : U → G} {W : Ω → G} {Z : Ω → U}

/-- Combining both shares reconstructs the launch code: `secretFromShares σ W (share₂ σ W Z) = Z`
when the encoding `σ` is injective. -/
theorem share_recover (hσ : Function.Injective σ) :
    secretFromShares σ W (share₂ σ W Z) = Z := sorry

end Recovery

end SecretSharing

end ProbabilityTheory
