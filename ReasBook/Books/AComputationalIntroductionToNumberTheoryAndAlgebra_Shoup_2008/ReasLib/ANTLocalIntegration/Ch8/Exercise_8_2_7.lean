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


/-- Printed Exercise 8.10. Prevalence conditional on the symptom is ten percent. -/
theorem disease_given_symptom {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D S : Set Ω)
    (hD : MeasurableSet D) (hS : MeasurableSet S) (hDS : D ⊆ S)
    (hd : μ.real D = 1 / 100) (hs : μ.real S = 1 / 10) :
    μ.real (D ∩ S) / μ.real S = 1 / 10 := by sorry

/-- Sensitivity and false-positive rates stay unchanged within the symptomatic group. -/
theorem disease_given_symptom_and_positive {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D S T : Set Ω)
    (hD : MeasurableSet D) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hDS : D ⊆ S) (hd : μ.real D = 1 / 100) (hs : μ.real S = 1 / 10)
    (sensitivity : μ.real (D ∩ S ∩ T) = (98 / 100) * μ.real (D ∩ S))
    (falsePositive : μ.real (Dᶜ ∩ S ∩ T) = (5 / 100) * μ.real (Dᶜ ∩ S)) :
    μ.real (D ∩ S ∩ T) / μ.real (S ∩ T) = 98 / 143 := by sorry

end AntStatements.Ch8
