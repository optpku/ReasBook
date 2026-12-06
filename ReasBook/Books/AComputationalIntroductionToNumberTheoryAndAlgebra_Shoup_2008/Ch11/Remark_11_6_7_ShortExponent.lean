/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import Mathlib.Analysis.Real.Sqrt

/-! The numerical square-root comparison in the source's illustrative remark.
The required size of the smooth part is an explicit condition. -/

@[expose] public section

namespace DiscreteLog

open AntStatements.Ch11

theorem searchCost_le_shortExponent (p : ℕ)
    (hpart : 2^80 ≤ sourceSmallPrimePowerPart p (2^80)) :
    Real.sqrt (2^80 : ℝ) +
        Real.sqrt ((2^160 : ℝ) / (sourceSmallPrimePowerPart p (2^80) : ℝ)) ≤
      2 * (2^40 : ℝ) := by
  sorry

end DiscreteLog
