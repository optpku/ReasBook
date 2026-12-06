/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceNoisyFactored

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AntStatements.Ch9

theorem noisy_rfn_error_given_first_halt (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (test : SourcePrimalityTest) :
    let μ := (sourceNoisyRFNTrial m test).toMeasure
    let F := {o : SourceNoisyRFNInput m | sourceNoisyRFNError o}
    let H := sourceNoisyRFNAccept (m := m)
    μ.real (F ∩ H) / μ.real H ≤ μ.real F / μ.real (F ∪ H) := by sorry

end AntStatements.Ch9
