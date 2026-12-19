/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_24
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_2_5
import ReasLib.Analysis.Convex.StrongConvex

/-! # Characteristic length and residual bounds for (4.4.35) -/

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- The characteristic quantity `ξ = L ‖x₀ - x*‖ / σ` attached to the modified Newton
convergence estimate. -/
def modifiedNewtonCharacteristicQuantity
    (σ : ℝ) (L : NNReal) (x0 xStar : E) : ℝ :=
  (L : ℝ) * ‖x0 - xStar‖ / σ

-- Proof sketch: unfold `modifiedNewtonCharacteristicQuantity`.
/-- Expanding `modifiedNewtonCharacteristicQuantity σ L x₀ x*` gives the textbook formula
`ξ = L ‖x₀ - x*‖ / σ`. -/
@[simp] theorem modifiedNewtonCharacteristicQuantity_def
    (σ : ℝ) (L : NNReal) (x0 xStar : E) :
    modifiedNewtonCharacteristicQuantity σ L x0 xStar =
      (L : ℝ) * ‖x0 - xStar‖ / σ :=
  rfl

/-- The local quadratic-convergence region for the modified Newton estimate consists of the points
`x` for which the characteristic quantity relative to `xStar` is strictly smaller than `1`. -/
def modifiedNewtonQuadraticConvergenceRegion
    (σ : ℝ) (L : NNReal) (xStar : E) : Set E :=
  {x | modifiedNewtonCharacteristicQuantity σ L x xStar < 1}

-- Proof sketch: unfold `modifiedNewtonQuadraticConvergenceRegion`.
/-- Membership in `modifiedNewtonQuadraticConvergenceRegion σ L xStar` is exactly the local
inequality `L ‖x - x*‖ / σ < 1`. -/
@[simp] theorem mem_modifiedNewtonQuadraticConvergenceRegion_iff
    (σ : ℝ) (L : NNReal) (xStar x : E) :
    x ∈ modifiedNewtonQuadraticConvergenceRegion σ L xStar ↔
      modifiedNewtonCharacteristicQuantity σ L x xStar < 1 :=
  Iff.rfl

namespace NewtonComparison

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {σ : ℝ} {L : NNReal} {xStar : E}

/-- Strong monotonicity of the gradient at the minimizer controls the distance. -/
theorem error_le_grad (hs : StrongConvexOn Set.univ σ f)
    (hf : f ∈ C22[L]) (hmin : IsMinOn f Set.univ xStar) (x : E) :
    σ * ‖x - xStar‖ ≤ ‖∇ f x‖ := by
  have hm := hs.gradientStrongMonotone_univ
    (fun z => ((hf.contDiff.differentiable (by norm_num)) z).hasGradientAt) x xStar
  rw [hmin.gradient_eq_zero, sub_zero] at hm
  by_cases hx : x = xStar
  · simp [hx]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).mp
  have hu := (le_abs_self _).trans (abs_real_inner_le_norm (x - xStar) (∇ f x))
  nlinarith only [hm, hu]

/-- Every linearized equation has a solution with the inverse-norm bound. -/
theorem solve (hσ : 0 < σ) (hs : StrongConvexOn Set.univ σ f)
    (hf : f ∈ C22[L]) (x v : E) :
    ∃ d : E, hessian f x d = v ∧ σ * ‖d‖ ≤ ‖v‖ := by
  have hl (d : E) : σ * ‖d‖ ≤ ‖hessian f x d‖ :=
    hessian_lower hs hσ hf.contDiff x d
  have hi : Function.Injective (hessian f x).toLinearMap := by
    intro y z hyz
    change hessian f x y = hessian f x z at hyz
    have hb := hl (y - z)
    rw [map_sub, hyz, sub_self, norm_zero] at hb
    by_contra hne
    exact (mul_pos hσ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge hb
  obtain ⟨d, hd⟩ := LinearMap.surjective_of_injective hi v
  change hessian f x d = v at hd
  exact ⟨d, hd, hd ▸ hl d⟩

end NewtonComparison
