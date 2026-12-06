/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_4_GammaRP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_3
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

open Filter Asymptotics
open scoped Asymptotics

namespace Ch10

theorem gammaRP_one_isLittleO_invLogPow (c : ℝ) (hc : 0 < c) :
    (fun m : ℕ ↦ ANTLocal.Primality.gamma m 1) =o[atTop]
      (fun m : ℕ ↦ (Real.log m) ^ (-c)) := by
  sorry

theorem gammaRP_two_pow_bound (l v : ℕ) (h : (l, v) ∈ gammaRPTwoPowBound) :
    (v : ℝ) ≤ -Real.logb 2 (ANTLocal.Primality.gamma (2 ^ l) 1) := by
  sorry

end Ch10
