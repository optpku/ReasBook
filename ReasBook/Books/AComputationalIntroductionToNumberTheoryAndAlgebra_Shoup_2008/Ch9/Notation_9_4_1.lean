/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- Exact loop-count/output law for uniform finite rejection, using the actual drawn domain and target subset. -/
def sourceFiniteRejection {T : Type*} [Fintype T] [Nonempty T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (A : Finset T) (hA : A.Nonempty) : PMF (ℕ × T) :=
  sourceRejectionLaw (PMF.uniformOfFintype T) (↑A : Set T) (by sorry)

theorem finite_rejection_loop_names {T : Type*} [Fintype T] [Nonempty T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (A : Finset T) (hA : A.Nonempty) :
    let law := sourceFiniteRejection A hA
    ((PMF.uniformOfFintype T).toMeasure (↑A : Set T)) =
      (A.card : ℝ≥0∞) / Fintype.card T ∧
    (∫⁻ o, (o.1 : ℝ≥0∞) ∂law.toMeasure) = (Fintype.card T : ℝ≥0∞) / A.card ∧
    law.map Prod.snd = PMF.uniformOfFinset A hA := by sorry

end AntStatements.Ch9
