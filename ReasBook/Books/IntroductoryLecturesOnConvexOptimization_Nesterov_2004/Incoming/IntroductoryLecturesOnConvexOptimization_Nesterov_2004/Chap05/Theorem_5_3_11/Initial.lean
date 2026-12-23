/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 381–382.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Penalty

open scoped Gradient NewtonDecrement HessianLocalNorm
open InnerProductSpace

noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BarrierPathFollowingScheme

variable {D : Set E} {ν : NNReal} {F : E → ℝ}
  [hs : IsSelfConcordantBarrierOnWith D ν F]
  {c : E} {x₀ : D} {β γ ε : ℝ} (p : BarrierPathFollowingScheme c F ν x₀ β γ ε)

variable [hp : HasPositiveDefiniteHessianOn D F]
  [hcl : Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]
include hs hp hcl

/-- Transport the objective norm from an analytic center to an approximately
centered point. This gives the coefficient of the very first positive step. -/
theorem initial_norm_bound (xStar : D) (hm : IsMinOn F D (xStar : E))
    (hstar : (hessian F (xStar : E)).det ≠ 0) {x : E} (hx : x ∈ D)
    (hd : (hessian F x).det ≠ 0) (hb : β < 1 / 2)
    (ha : hessianDualNormVector F x hd (∇ F x) ≤ β) (w : E) :
    hessianDualNormVector F x hd w ≤
      ((1 - β) / (1 - 2 * β)) * hessianDualNormVector F (xStar : E) hstar w := by
  let δ := λ[F; x | hx]
  have hdβ : δ ≤ β := by
    unfold δ
    rw [NewtonDecrement.ofPosDefMem_def]
    exact ha
  have hδ : δ < 1 / ((1 : NNReal) : ℝ) := by norm_num; linarith
  let r := ‖(xStar : E) - x‖[F; x]
  have hr : r ≤ δ / (1 - δ) := by
    have h := (selfConcordant_minimizerDistance_bounds_of_newtonDecrement_lt_inv
      (Mf := 1) (f := F) xStar hx hm hδ).2
    rw [show x - (xStar : E) = -((xStar : E) - x) by abel,
      hessianLocalNorm_neg, selfConcordantOmegaPrimeStar_apply] at h
    simpa only [NNReal.coe_one, one_mul, NewtonDecrement.omegaStarArgOfPosDefMem,
      selfConcordantOmegaStarArg] using h
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - 2 * β := by linarith
  have h3 : 0 < 1 - δ := by linarith
  have hr' : r ≤ β / (1 - β) := hr.trans ((div_le_div_iff₀ h3 h1).mpr (by nlinarith))
  have hr1 : r < 1 := hr'.trans_lt ((div_lt_one h1).mpr (by linarith))
  have hc : (1 - r)⁻¹ ≤ (1 - β) / (1 - 2 * β) := by
    rw [← one_div,div_le_div_iff₀ (sub_pos.mpr hr1) h2]
    linarith only [(le_div_iff₀ h1).mp hr']
  have hmem : (xStar : E) ∈ openDikinEllipsoid F x (1 / ((1 : NNReal) : ℝ)) := by
    rw [mem_openDikinEllipsoid_iff]
    simpa using hr1
  let h := hs.toIsStandardSelfConcordantOn
  have hseg := h.convexOn.1.segment_subset hx xStar.2
  have hi := (hessian_loewner_bounds_along_segment (Mf := 1)
    h.isOpen_domain h.contDiffOn hseg (fun _ hz => h.hessian_isPositive (hseg hz))
      (fun _ hz => h.third_deriv_bound (hseg hz)) hmem).2
  have hu : hessian F (xStar : E) ≤ ((1 - r)^2)⁻¹ • hessian F x := by
    simpa only [NNReal.coe_one, one_mul] using hi
  rw [norm_eq_dual (ν := ν) hx, norm_eq_dual (ν := ν) xStar.2]
  apply hessianDualLocalNorm_ofDetNeZero_le_of_localNorm_le_common
    (Mf := 1) (f := F) xStar.2 hx (div_nonneg h1.le h2.le) _ hstar hd
  intro v
  have hv := hessianLocalNorm_le_mul_of_loewner_upper (v := v) (by positivity) hu
  rw [Real.sqrt_inv, Real.sqrt_sq (sub_nonneg.mpr hr1.le)] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right hc (hessianLocalNorm_nonneg _ _ _))

end BarrierPathFollowingScheme
