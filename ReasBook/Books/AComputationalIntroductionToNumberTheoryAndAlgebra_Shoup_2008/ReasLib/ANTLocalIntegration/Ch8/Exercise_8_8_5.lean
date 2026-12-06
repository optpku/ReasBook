/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory.PMF

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
  [Fintype S]

/-- Compare the two pushforward laws after conditioning the same sample space on `B`. -/
def randomVariableConditionalStatisticalDistance (p : PMF Ω) (X Y : Ω → S)
    (B : Set Ω) (hB : p.toMeasure B ≠ 0) : ℝ :=
  ((p.condPMF B hB).map X).statisticalDistance ((p.condPMF B hB).map Y)

theorem Exercise_8_8_5 {ι : Type*} [Fintype ι]
    (p : PMF Ω) (X Y : Ω → S) (B : Set Ω) (Bᵢ : ι → Set Ω) (hB : p.toMeasure B ≠ 0)
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint Bᵢ) (hunion : ⋃ i, Bᵢ i = B) :
    randomVariableConditionalStatisticalDistance p X Y B hB * (p.toMeasure B).toReal ≤
      ∑ i : ι, if h : p.toMeasure (Bᵢ i) ≠ 0 then
        randomVariableConditionalStatisticalDistance p X Y (Bᵢ i) h *
          (p.toMeasure (Bᵢ i)).toReal
      else 0 := by sorry

end ProbabilityTheory.PMF
