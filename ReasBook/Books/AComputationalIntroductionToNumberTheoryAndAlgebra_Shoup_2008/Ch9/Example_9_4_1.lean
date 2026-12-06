/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceExecutionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- Uniform rejection sampling on an actual nonempty subset. -/
theorem uniform_subset_rejection {T : Type*} [Fintype T] [Nonempty T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (A : Finset T) (hA : A.Nonempty) :
    let p := PMF.uniformOfFintype T
    let law := sourceRejectionLaw p (↑A : Set T) (by sorry)
    (∀ t, (law.map Prod.snd) t = if t ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0) ∧
    (∫⁻ o, (o.1 : ℝ≥0∞) ∂law.toMeasure) = (Fintype.card T : ℝ≥0∞) / A.card := by sorry

end AntStatements.Ch9
