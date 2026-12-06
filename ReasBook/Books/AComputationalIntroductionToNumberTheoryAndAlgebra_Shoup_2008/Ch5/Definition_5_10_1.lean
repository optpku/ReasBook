/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_10_1_LogarithmicIntegral

@[expose] public section

namespace Nat

/-- The principal-value convention adds the same positive constant for every x > 1. -/
theorem logarithmicIntegralZero_eq' (x : ℝ) (hx : 1 < x) :
    logarithmicIntegralZero x = logarithmicIntegral x + integral_zero_two_log :=
  logarithmicIntegralZero_eq x hx

theorem integral_zero_two_log_pos' : 0 < integral_zero_two_log :=
  integral_zero_two_log_pos

#check integral_zero_two_log_approx

end Nat
