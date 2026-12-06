/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_2
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Proposition_20_5_5
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch20.EDFPartitions.Proposition_20_5_11
theorem pair_tail (r n : ℕ) (i j : Fin r) (h : i ≠ j) :
    probability r n (fun a ↦ SamePrefix a i j)=1/(2:ℚ)^n := Proposition_20_5_5.pair_tail r n i j h
theorem loop_tail (r n : ℕ) (hn : 1 ≤ n) :
    activeProbability r (n-1) ≤ (r:ℚ)^2/(2:ℚ)^n := Proposition_20_5_5.loop_tail r n hn
theorem loop_expectation_as_tails (r : ℕ) :
    expectedLoops r=∑' n : ℕ,
      if 1 ≤ n then ENNReal.ofReal (activeProbability r (n-1):ℝ) else 0 := Proposition_20_5_5.loop_expectation_as_tails r
theorem logarithmic_loop_expectation (r : ℕ) (hr : 2 ≤ r) :
    expectedLoops r ≤ ENNReal.ofReal (2*Real.log r/Real.log 2+2) := Proposition_20_5_5.logarithmic_loop_expectation r hr
end ANTLocal.Ch20.EDFPartitions.Proposition_20_5_11
