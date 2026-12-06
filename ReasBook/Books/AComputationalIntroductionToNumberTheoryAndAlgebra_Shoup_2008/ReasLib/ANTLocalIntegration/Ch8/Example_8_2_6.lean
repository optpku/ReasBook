/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AntStatements.Ch8

/-- Printed Example8.13. Bayes' rule with prevalence1%, sensitivity98%, and false positives5%. -/
theorem posterior_given_positive {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D T : Set Ω)
    (hD : MeasurableSet D) (hT : MeasurableSet T)
    (prevalence : μ.real D = 1 / 100)
    (sensitivity : μ.real (D ∩ T) = (98 / 100) * μ.real D)
    (falsePositive : μ.real (Dᶜ ∩ T) = (5 / 100) * μ.real Dᶜ) :
    μ.real T = 593 / 10000 ∧ μ.real (D ∩ T) / μ.real T = 98 / 593 := by sorry

end AntStatements.Ch8
