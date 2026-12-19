/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_22.OriginalEstimates
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionScheme
import ReasLib.Optimization.ConditionNumber.Regularization

/-! # A scalar family for the original cubic Newton estimates -/

noncomputable section

namespace AcceleratedCubic.Excursion.Legacy

open scoped Gradient DegreeConditioning FunctionClasses Topology
open Filter CubicComparison CubicConditioning HasLipschitzContinuousHessian
open HasUniformConvexityParameterOfDegree

/-- A quadratic and a cubic with a common minimizer and unit Hessian Lipschitz constant. -/
def objective (μ z x : ℝ) := μ * powerDistance 2 z x + 1/2 * powerDistance 3 z x

variable {μ z : ℝ}

theorem bound (μ z : ℝ) : objective μ z ∈ C22[1] := by
  have h := combination (QuadraticDistance.bound z) (powerDistance_three_mem_C22 z) μ (1/2)
  rw [show ‖μ‖₊ * 0 + ‖(1/2:ℝ)‖₊ * 2 = 1 by apply NNReal.eq; simp] at h
  exact h

theorem convex (hμ : 0 ≤ μ) (z : ℝ) : ConvexOn ℝ Set.univ (objective μ z) :=
  ((power_convex z (le_refl (2:ℝ))).smul hμ).add
    ((power_convex z (by norm_num : (2:ℝ) ≤ 3)).smul (by norm_num : (0:ℝ) ≤ 1/2))

theorem minimum (hμ : 0 ≤ μ) (z : ℝ) : IsMinOn (objective μ z) Set.univ z := by
  intro x _
  change objective μ z z ≤ objective μ z x
  simp only [objective, powerDistance_apply, sub_self, norm_zero]
  norm_num
  positivity

theorem three (hμ : 0 ≤ μ) (z : ℝ) :
    UniformConvexOn Set.univ (uniformConvexPowerModulus (1/4) 3) (objective μ z) := by
  have h := combine_witness (power_convex z (le_refl (2:ℝ)))
    (uniformConvexOn_powerDistance (by norm_num : (2:ℝ) ≤ 3) z)
    hμ (by norm_num : (0:ℝ) ≤ 1/2)
  rw [show (1:ℝ)/2*((1/2:ℝ)^(3-2:ℝ)) = 1/4 by norm_num] at h
  exact h

theorem two (hμ : 0 ≤ μ) (z : ℝ) :
    UniformConvexOn Set.univ (uniformConvexPowerModulus μ 2) (objective μ z) := by
  have h := combine_witness (power_convex z (by norm_num : (2:ℝ) ≤ 3))
    (uniformConvexOn_powerDistance (le_refl (2:ℝ)) z)
    (by norm_num : (0:ℝ) ≤ 1/2) hμ
  rw [show objective μ z = fun x => 1/2*powerDistance 3 z x+μ*powerDistance 2 z x from
    funext fun x => add_comm _ _]
  simpa only [sub_self,Real.rpow_zero,mul_one] using h

theorem finite (μ z : ℝ) : HasIteratedFDerivLipschitzConstantOfDegree 3 (objective μ z) :=
  HasIteratedFDerivLipschitzConstantOfDegree.of_constant (taylor (bound μ z))

theorem cubic (hμ : 0 ≤ μ) (z : ℝ) :
    HasUniformConvexityParameterOfDegree 3 (objective μ z) :=
  of_witness (by decide) (by norm_num : (0:ℝ) < 1/4) (by simpa using three hμ z)

theorem nondegenerate (hμ : 0 < μ) (z : ℝ) : IsInFunctionClassF23 (objective μ z) :=
  ⟨of_witness (by decide) hμ (by simpa using two hμ.le z), cubic hμ.le z, finite μ z⟩

theorem grad (μ z x : ℝ) :
    ∇ (objective μ z) x = (μ + |x - z| / 2) * (x - z) := by
  unfold objective
  rw [gradient_combination (QuadraticDistance.bound _) (powerDistance_three_mem_C22 _),
    QuadraticDistance.gradient_eq]
  dsimp only
  rw [(hasGradientAt_powerDistance (by norm_num : (2:ℝ) ≤ 3) z x).gradient]
  norm_num [Real.norm_eq_abs]
  ring

theorem second (μ z x u : ℝ) :
    hessian (objective μ z) x u = (μ + |x-z|) * u := by
  unfold objective
  rw [hessian_combination (QuadraticDistance.bound _) (powerDistance_three_mem_C22 _),
    QuadraticDistance.hessian_eq, hessian_powerDistance_three]
  simp [Real.norm_eq_abs]
  by_cases he : x-z = 0
  · simp [he]
  have h := abs_pos.mpr he
  field_simp
  nlinarith only [congrArg (fun v : ℝ => v * u) (sq_abs (x-z))]

theorem sharp (μ z : ℝ) [HasIteratedFDerivLipschitzConstantOfDegree 3 (objective μ z)] :
    L[3](objective μ z) = 1 := by
  apply constant_eq
  refine ⟨bound μ z, ?_⟩
  intro c hc
  have hh := HasLipschitzContinuousHessian.norm_sub_le
    (show objective μ z ∈ C22[c] from hc) (z+1) z
  have h := ((hessian (objective μ z) (z+1)-hessian (objective μ z) z).le_opNorm 1).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  simp [second] at h
  exact_mod_cast h

theorem realize {x S : ℕ → ℝ} (hμ : 0 ≤ μ) (h : Orbit (objective μ z) x S)
    [HasIteratedFDerivLipschitzConstantOfDegree 3 (objective μ z)] :
    ∃ m : AcceleratedCubicNewtonMethod (objective μ z) L[3](objective μ z) 0, m.x = x := by
  rw [sharp]
  exact h.realize (bound μ z) (convex hμ z)

end AcceleratedCubic.Excursion.Legacy
