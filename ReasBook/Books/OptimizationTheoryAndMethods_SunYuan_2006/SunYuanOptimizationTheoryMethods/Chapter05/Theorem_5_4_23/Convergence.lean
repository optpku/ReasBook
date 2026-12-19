/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Region

/-!
# Wolfe–Powell line search for the restricted Broyden family
-/

open Filter Topology RestrictedBroydenAmbient Matrix QuasiNewton.Broyden
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ

variable {D : Set (Point n)} {f : Point n → ℝ}

/-- Equations (5.4.30)–(5.4.31), including the instruction immediately
following them to take the unit step when both tests hold. -/
def RestrictedBroydenMethod.UnitFirst (A : RestrictedBroydenMethod D f) : Prop :=
  ∀ k, f (A.x k + A.d k) ≤ f (A.x k) + A.rho * ⟪A.g k,A.d k⟫ →
    A.sigma * ⟪A.g k,A.d k⟫ ≤ ⟪gradient f (A.x k + A.d k), A.d k⟫ → A.α k = 1

namespace RestrictedBroydenAnalysis

variable (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (W : RestrictedBroydenMethod D f)

theorem wolfe_search (hB : W.B0.PosDef) : Search W.toRestrictedBroydenRun := by
  have hρ := W.wolfeParameters.rho_pos
  have hσ := W.wolfeParameters.sigma_lt_one
  refine ⟨W.rho * (1-W.sigma), mul_pos hρ (sub_pos.mpr hσ), fun k => ?_⟩
  let A := W.toRestrictedBroydenRun
  have hdec := W.armijo k
  have hcurv := W.curvature k
  rw [dot_inner] at hdec
  rw [dot_inner,dot_inner] at hcurv
  have hd := dp A k
  have hleft : (1-W.sigma) * (-⟪s A k,A.g k⟫) ≤ d A k := by
    rw [d, y, step_eq, real_inner_smul_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, ← real_inner_comm (A.d k) (A.g (k+1)),
      ← real_inner_comm (A.d k) (A.g k)]
    change W.sigma * ⟪A.g k,A.d k⟫ ≤ ⟪A.g (k+1),A.d k⟫ at hcurv
    linarith only [mul_le_mul_of_nonneg_left hcurv (A.stepSize_pos k).le]
  have hp : ⟪s A k,A.g k⟫ < 0 := by
    have hneg := bp A k
    rw [p, action_step A hB,real_inner_smul_right] at hneg
    exact neg_of_mul_pos_right hneg (neg_nonpos.mpr (A.stepSize_pos k).le)
  have hh : W.rho * (-⟪s A k,A.g k⟫) ≤ f (A.x k) - f (A.x (k+1)) := by
    rw [step_eq, real_inner_smul_left, real_inner_comm]
    change f (A.x (k+1)) ≤ f (A.x k) + W.rho * A.α k * ⟪A.g k,A.d k⟫ at hdec
    linarith only [hdec]
  calc
    _ = W.rho * (-⟪s A k,A.g k⟫) * ((1-W.sigma) * (-⟪s A k,A.g k⟫)) := by
      change W.rho * (1-W.sigma) * ⟪s A k,A.g k⟫ ^ 2 = _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hleft (mul_nonneg hρ.le (neg_nonneg.mpr hp.le))
      |>.trans (mul_le_mul_of_nonneg_right hh hd.le)

include h in
theorem wolfe_unit (hB : W.B0.PosDef) (hy : BoundedSecants W.toRestrictedBroydenRun)
    (hρ : W.rho < 1/2) (hfirst : W.UnitFirst) :
    ∀ᶠ k in atTop, W.α k = 1 := by
  let A := W.toRestrictedBroydenRun
  have hs : Search A := wolfe_search W hB
  have hgrad : ∀ᶠ x in 𝓝 h.xStar, HasGradientAt f (gradient f x) x := by
    filter_upwards [Metric.ball_mem_nhds h.xStar h.ε_pos] with x hx
    have hcx := h.contDiffOn.contDiffAt (Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds hx) h.ball_subset_domain)
    exact (hcx.differentiableAt (by norm_num)).hasGradientAt
  have hpos := W.wolfeParameters.rho_pos
  have hw := QuasiNewton.eventually_wolfe_unit_step
    hpos hρ (hpos.trans W.wolfeParameters.rho_lt_sigma) W.wolfeParameters.sigma_lt_one
    h.m_pos (quadratic h) hgrad (grad_strict h) (grad_zero h)
    (iterates_converge h A hB hy hs) (direction_error h A hB hy hs)
  filter_upwards [hw] with k hk
  rw [grad_eq] at hk
  exact hfirst k hk.1 hk.2

theorem wolfe_rate (hB : W.B0.PosDef) (hy : BoundedSecants W.toRestrictedBroydenRun)
    (hρ : W.rho < 1/2) (hfirst : W.UnitFirst) :
    HasSuperlinearConvergenceTo W.x h.xStar :=
  rate h W.toRestrictedBroydenRun hB hy (wolfe_search W hB)
    (tendsto_const_nhds.congr' ((wolfe_unit h W hB hy hρ hfirst).mono fun _ hk => hk.symm))

end RestrictedBroydenAnalysis

end
