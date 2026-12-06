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

/-- One iteration chooses y uniformly in1..4 and then z uniformly in1..y. -/
def sourceOneToFourTrial : PMF (Fin 4 × Fin 4) := PMF.ofFintype
  (fun o => if o.2.val ≤ o.1.val then
    (1 / 4 : ℝ≥0∞) * (o.1.val + 1 : ℝ≥0∞)⁻¹ else 0) (by sorry)

/-- The exact bias introduced by accepting z=1. -/
theorem one_to_four_rejection_example :
    let A := {o : Fin 4 × Fin 4 | o.2.val = 0}
    let law := sourceRejectionLaw sourceOneToFourTrial A (by sorry)
    sourceOneToFourTrial.toMeasure.real A = 25 / 48 ∧
    (∫⁻ o, (o.1 : ℝ≥0∞) ∂law.toMeasure) = 48 / 25 ∧
    (∀ t : Fin 4, ((law.map (fun o => o.2.1.val + 1)) (t.val + 1)).toReal =
      12 / (25 * (t.val + 1 : ℝ))) := by sorry

end AntStatements.Ch9
