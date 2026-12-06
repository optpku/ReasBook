/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AntStatements.Ch9

/-- Actual subset rejection stops at the first accepted fresh uniform draw,
with every earlier draw outside the target subset. -/
theorem uniform_subset_rejection_algorithm {Ω T : Type*} [MeasurableSpace Ω]
    [Fintype T] [Nonempty T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset T) (hA : A.Nonempty)
    (draw : ℕ → Ω → T)
    (hlaw : ∀ i, HasLaw (draw i) (PMF.uniformOfFintype T).toMeasure μ)
    (hind : iIndepFun draw μ) :
    μ {ω | ∃ i, draw i ω ∈ A} = 1 ∧
    ∀ᵐ ω ∂μ, let n := sourceFirstAccept draw (↑A : Set T) ω
      draw n ω ∈ A ∧ ∀ i < n, draw i ω ∉ A := by sorry

end AntStatements.Ch9
