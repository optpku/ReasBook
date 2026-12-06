/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Analysis.SpecialFunctions.SubexponentialParameter
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL

public section

namespace Ch15

/-- The natural-number parameters used by the algorithm have exactly the
two source growth conditions. -/
theorem sieveParameterGrowth_iff (y z : ℕ → ℕ) :
    SubexponentialParameterAssumption (fun n => y n) (fun n => z n) ↔
      ANTLocal.SEDL.SubexponentialParameter y (1/2) ∧
      ANTLocal.SEDL.SubexponentialParameter z (1/2) := by sorry

end Ch15
