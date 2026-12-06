/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open Filter MeasureTheory Topology

namespace Nat

/-- Cauchy principal value of the logarithmic integral for x > 1. -/
noncomputable def logarithmicIntegralZero (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ ↦
    (∫ t in (0 : ℝ)..(1 - ε), 1 / Real.log t) +
    (∫ t in (1 + ε)..x, 1 / Real.log t))

noncomputable def integral_zero_two_log : ℝ := logarithmicIntegralZero 2

theorem integral_zero_two_log_def : integral_zero_two_log = logarithmicIntegralZero 2 := rfl

theorem integral_zero_two_log_pos : 0 < integral_zero_two_log := by
  sorry

theorem integral_zero_two_log_approx :
    1.0451 < integral_zero_two_log ∧ integral_zero_two_log < 1.0453 := by
  sorry

theorem logarithmicIntegralZero_eq (x : ℝ) (hx : 1 < x) :
    logarithmicIntegralZero x = logarithmicIntegral x + integral_zero_two_log := by
  sorry

theorem logarithmicIntegralZero_eventuallyEq :
    logarithmicIntegralZero =ᶠ[atTop]
      fun x : ℝ ↦ logarithmicIntegral x + integral_zero_two_log := by
  sorry

end Nat
