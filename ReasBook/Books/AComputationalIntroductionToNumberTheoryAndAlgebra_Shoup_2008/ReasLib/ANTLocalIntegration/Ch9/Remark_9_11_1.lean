/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_11_1

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AntStatements.Ch9

theorem noisy_rfn_error_or_first_halt (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (test : SourcePrimalityTest) :
    let μ := (sourceNoisyRFNTrial m test).toMeasure
    let F := {o : SourceNoisyRFNInput m | sourceNoisyRFNError o}
    let H := sourceNoisyRFNAccept (m := m)
    μ.real (F ∪ H) =
      sourceRFNDelta m test + sourceGFactor m * (1 - sourceRFNDelta m test) ∧
    sourceGFactor m ≤ μ.real (F ∪ H) := by sorry

end AntStatements.Ch9
