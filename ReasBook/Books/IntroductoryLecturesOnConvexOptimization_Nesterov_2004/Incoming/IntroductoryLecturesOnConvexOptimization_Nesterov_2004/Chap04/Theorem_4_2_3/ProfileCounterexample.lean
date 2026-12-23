/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHistoryResidual
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileViolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the accelerated cubic estimate of Theorem 4.2.3
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Topology
open Filter

theorem approximation : ∃ l : ℕ → Landing, Landing.Approximates l := by
  obtain ⟨r,hr,he⟩ := History.matched
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.prepared he)
  choose l h₁ h₂ h₃ h₄ using fun n => (hN (n+N) (Nat.le_add_left _ _)).landing
  have ht := tendsto_add_atTop_nat N
  refine ⟨l,?_,?_,?_,?_⟩
  · simpa only [h₁,Function.comp_def] using History.J_inv.comp ht
  · simpa only [h₂,Function.comp_def] using hr.center_limit.comp ht
  · simpa only [h₃,Function.comp_def] using hr.slope_limit.comp ht
  simpa only [h₄,Function.comp_def,zero_smul] using
    ((hr.terminal_limit he).comp ht).smul_const axial

/-- Failure with the larger numerator 14, from the prescribed cubic initialization.
The Lipschitz parameter is one and the estimating function has C = 6. -/
theorem counterexample :
    ∃ (f : Plane → ℝ) (m : AcceleratedCubicNewtonMethod f 1 0) (z : Plane) (k : ℕ),
      f ∈ C22[1] ∧ ConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ z ∧ 1 ≤ k ∧
      14 * ‖(0:Plane)-z‖^3 / ((k:ℝ)*(k+1)*(k+2)) < f (m k)-f z := by
  obtain ⟨f,m,z,k,hf,hc,hz,hk,_,he⟩ := approximation.choose_spec.violation
  exact ⟨f,m,z,k,hf,hc,hz,hk,he⟩

/-- The exact numerator in (4.2.47) is 8. The example does not rely on a
spurious minimizer of an estimating function or a nonstandard first step. -/
theorem printed_counterexample :
    ∃ (f : Plane → ℝ) (m : AcceleratedCubicNewtonMethod f 1 0) (z : Plane) (k : ℕ),
      f ∈ C22[1] ∧ ConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ z ∧ 1 ≤ k ∧
      8 * ‖(0:Plane)-z‖^3 / ((k:ℝ)*(k+1)*(k+2)) < f (m k)-f z := by
  obtain ⟨f,m,z,k,hf,hc,hz,hk,he⟩ := counterexample
  exact ⟨f,m,z,k,hf,hc,hz,hk,lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 14) (by positivity))
    (by positivity)) he⟩

end Profile

end AcceleratedCubic.Excursion
