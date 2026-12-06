/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceLeftoverHash
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- A uniform independent key focuses a low-quality source into a nearly uniform output. -/
theorem randomness_extraction_from_collision_bound {R S T : Type*}
    [Fintype R] [Nonempty R] [Fintype S] [Fintype T] [Nonempty T] [DecidableEq T]
    (hash : R → S → T) (p : PMF S) (α β : ℝ) (hα : 0 ≤ α)
    (hsource : sourceCollisionProbability p ≤ β)
    (hhash : ∀ s t, s ≠ t →
      ((Finset.univ.filter (fun r => hash r s = hash r t)).card : ℝ) / Fintype.card R ≤
        (1 + α) / Fintype.card T) :
    let joint := independentHashLaw hash p
    joint.statisticalDistance (PMF.uniformOfFintype (R × T)) ≤
      (1 / 2) * Real.sqrt (Fintype.card T * β + α) ∧
    (joint.map Prod.snd).statisticalDistance (PMF.uniformOfFintype T) ≤
      (1 / 2) * Real.sqrt (Fintype.card T * β + α) := by sorry

end AntStatements.Ch8
