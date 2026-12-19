/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_17
import ReasLib.Analysis.Convex.UniformConvexity.Growth

/-! # Conditioning at a minimizer in the class (4.2.76) -/

noncomputable section

open scoped ConstrainedArgmin Gradient DegreeConditioning FunctionClasses

universe u

namespace NondegenerateCubic

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E}


theorem quadratic_growth (hmin : IsMinOn f Set.univ xStar) (x : E) :
    σ[2](f) / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have hh := HasUniformConvexityParameterOfDegree.growth_of_isMinOn
    (p := 2) (x := x) hmin
  change 1 / ((2 : ℕ) : ℝ) * σ[2](f) * ‖x - xStar‖ ^ ((2 : ℕ) : ℝ) ≤ _ at hh
  rw [Real.rpow_natCast] at hh
  norm_num at hh
  linarith

theorem cubic_growth (hmin : IsMinOn f Set.univ xStar) (x : E) :
    σ[3](f) / 3 * ‖x - xStar‖ ^ 3 ≤ f x - f xStar := by
  have hh := HasUniformConvexityParameterOfDegree.growth_of_isMinOn
    (p := 3) (x := x) hmin
  change 1 / ((3 : ℕ) : ℝ) * σ[3](f) * ‖x - xStar‖ ^ ((3 : ℕ) : ℝ) ≤ _ at hh
  rw [Real.rpow_natCast] at hh
  norm_num at hh
  linarith

private theorem exists_direction (g : E → ℝ) [g ∈ 𝓕₂₃] : ∃ d : E, d ≠ 0 := by
  by_contra! h
  obtain ⟨c, hc⟩ :=
    (inferInstance : HasUniformConvexityParameterOfDegree 3 g).bddAbove
  let r := max 0 c + 1
  have hp : 0 < r := by unfold r; linarith [le_max_left (0 : ℝ) c]
  have hh : UniformConvexOn Set.univ (uniformConvexPowerModulus r ((3 : ℕ) : ℝ)) g := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    rw [h x, h y]
    simp [uniformConvexPowerModulus, ← add_mul, hab]
  have hr : r ≤ c := hc (show r ∈ _ from ⟨hp, hh⟩)
  unfold r at hr
  linarith [le_max_right (0 : ℝ) c]

/-- Comparing the global cubic growth to the Taylor upper bound on a ray
gives a lower bound on the Hessian Lipschitz constant. -/
theorem twice_sigma_le (hmin : IsMinOn f Set.univ xStar) (hf : f ∈ C22[L[3](f)]) :
    2 * σ[3](f) ≤ (L[3](f) : ℝ) := by
  obtain ⟨d, hd⟩ := exists_direction f
  by_contra! hh
  let a := (2 * σ[3](f) - (L[3](f) : ℝ)) * ‖d‖ ^ 3
  let b := 3 * inner ℝ (hessian f xStar d) d
  have ha : 0 < a := mul_pos (sub_pos.mpr hh) (pow_pos (norm_pos_iff.mpr hd) _)
  let t := (|b| + 1) / a
  have ht : 0 < t := by unfold t; positivity
  have hge := cubic_growth hmin (t • d + xStar)
  have hle := (abs_le.mp
    (HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le hf xStar (t • d + xStar))).2
  rw [secondOrderTaylorModelAt_apply, hmin.gradient_eq_zero, inner_zero_left,
    add_sub_cancel_right, map_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht.le] at hle
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le] at hge
  have hbad : a * t ≤ b := by
    apply le_of_mul_le_mul_right _ (show 0 < t ^ 2 by positivity)
    unfold a b
    linarith only [hge, hle]
  unfold t at hbad
  rw [mul_div_cancel₀ _ ha.ne'] at hbad
  linarith [le_abs_self b]

/-- Distance is bounded by twice the gradient norm divided by σ₂.
This version only uses growth and ordinary convexity. -/
theorem dist_le_gradient (hmin : IsMinOn f Set.univ xStar) (hf : f ∈ C22[L[3](f)])
    (x : E) : σ[2](f) * ‖x - xStar‖ ≤ 2 * ‖∇ f x‖ := by
  have hc := HasUniformConvexityParameterOfDegree.convexOn_univ (p := 2) (f := f)
  have hd : DifferentiableWithinAt ℝ f Set.univ x :=
    ((hf.contDiff.contDiffAt (x := x)).differentiableAt (by norm_num)).differentiableWithinAt
  have hp : f x + inner ℝ (∇ f x) (xStar - x) ≤ f xStar := by
    simpa [gradientWithin, gradient, fderivWithin_univ] using
      hc.lower_tangent_plane x (by simp) hd xStar (by simp)
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (∇ f x) (xStar - x))
  rw [norm_sub_rev xStar] at hcs
  rcases (norm_nonneg (x - xStar)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ h
  linarith only [quadratic_growth hmin x, hp, hcs]

end NondegenerateCubic
