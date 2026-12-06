/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Data.Finset.Powerset
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable


/-- Printed Example8.32. Inclusion-exclusion is first an identity of indicator variables. -/
theorem indicator_inclusion_exclusion {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Set Ω) [∀ i, DecidablePred (A i)] (ω : Ω) :
    (if ∃ i, ω ∈ A i then (1 : ℝ) else 0) =
      ∑ J ∈ (Finset.univ : Finset ι).powerset.erase ∅,
        (-1 : ℝ) ^ (J.card - 1) * (if ∀ i ∈ J, ω ∈ A i then 1 else 0) := by
  classical
  sorry

/-- Taking expectations gives the inclusion-exclusion probability formula. -/
theorem probability_inclusion_exclusion {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ι → Set Ω) :
    μ.real (⋃ i, A i) =
      ∑ J ∈ (Finset.univ : Finset ι).powerset.erase ∅,
        (-1 : ℝ) ^ (J.card - 1) * μ.real (⋂ i ∈ J, A i) := by sorry

end AntStatements.Ch8
