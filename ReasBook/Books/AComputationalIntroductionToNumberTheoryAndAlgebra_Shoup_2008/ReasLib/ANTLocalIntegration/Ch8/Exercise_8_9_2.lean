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

/-- Universal families allow the alpha=0 specialization of the leftover hash lemma. -/
theorem universal_leftover_bound {R S T : Type*} [Fintype R] [Nonempty R]
    [Fintype S] [Fintype T] [Nonempty T] [DecidableEq T]
    (hash : R → S → T) (p : PMF S)
    (hhash : HashFamily.IsAlmostUniversal hash ((Fintype.card T : ℚ)⁻¹)) :
    (independentHashLaw hash p).statisticalDistance (PMF.uniformOfFintype (R × T)) ≤
      (1 / 2) * Real.sqrt (Fintype.card T * sourceCollisionProbability p) := by sorry

end AntStatements.Ch8
