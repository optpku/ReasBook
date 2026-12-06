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


/-- Membership in prescribed subsets of independent finite-valued variables gives independent events. -/
theorem independent_membership_events {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ∀ i, Ω → S i)
    (A : ∀ i, Set (S i)) (hX : iIndepFun X μ) :
    iIndepSet (fun i => X i ⁻¹' A i) μ := by sorry

end AntStatements.Ch8
