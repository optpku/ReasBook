/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 381–382.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Basic

open scoped Gradient NewtonDecrement HessianLocalNorm
open InnerProductSpace

noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BarrierPathFollowingScheme

variable {D : Set E} {ν : NNReal} {F : E → ℝ}
  [hs : IsSelfConcordantBarrierOnWith D ν F]

theorem norm_eq_dual {x v : E} (hx : x ∈ D) (hd : (hessian F x).det ≠ 0) :
    hessianDualNormVector F x hd v =
      HessianDualLocalNorm.ofDetNeZero F x
        (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 hx) hd (toDual ℝ E v) := by
  rw [hessianDualNormVector_def, HessianDualLocalNorm.ofDetNeZero_def]
  simp only [LinearIsometryEquiv.symm_apply_apply, toDual_apply_apply]

include hs

theorem norm_pos {x v : E} (hx : x ∈ D) (hd : (hessian F x).det ≠ 0) (hv : v ≠ 0) :
    0 < hessianDualNormVector F x hd v := by
  have h : 0 ≤ hessianDualNormVector F x hd v := Real.sqrt_nonneg _
  exact h.lt_of_ne (fun he => hv (eq_zero_of_hessianDualNormVector_eq_zero
    (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 hx) hd he.symm))

theorem penalty_gradient (c : E) (t : ℝ) {x : E} (hx : x ∈ D) :
    ∇ (centralPathPenaltyObjective c F t) x = t • c + ∇ F x :=
  (hasGradientAt_centralPathPenaltyObjective c F t
    ((hs.toIsStandardSelfConcordantOn.contDiffOn.contDiffAt
      (hs.toIsStandardSelfConcordantOn.isOpen_domain.mem_nhds hx)).differentiableAt
      (by norm_num))).gradient

theorem penalty_hessian (c : E) (t : ℝ) {x : E} (hx : x ∈ D) :
    hessian (centralPathPenaltyObjective c F t) x = hessian F x := by
  have h : ∇ (centralPathPenaltyObjective c F t) =ᶠ[nhds x] fun y => t • c + ∇ F y := by
    filter_upwards [hs.toIsStandardSelfConcordantOn.isOpen_domain.mem_nhds hx] with y hy
    exact penalty_gradient (ν := ν) c t hy
  exact h.fderiv_eq.trans (fderiv_const_add _)

theorem penalty_posdef [hp : HasPositiveDefiniteHessianOn D F] (c : E) (t : ℝ) :
    HasPositiveDefiniteHessianOn D (centralPathPenaltyObjective c F t) := by
  constructor
  · intro x hx
    rw [penalty_hessian (ν := ν) c t hx]
    exact hp.isPositive hx
  · intro x hx v hv
    rw [penalty_hessian (ν := ν) c t hx]
    exact hp.posdef hx hv

omit hs in
theorem penalty_closed [hc : Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]
    (c : E) (t : ℝ) :
    Fact (ClosedConvexFunction (fenchelPrimalExtension D (centralPathPenaltyObjective c F t))) := by
  have he : centralPathPenaltyObjective c F t =
      (fun y => F y - toDual ℝ E (-(t • c)) y) := by
    funext y
    simp [centralPathPenaltyObjective, real_inner_smul_left, add_comm]
  rw [he]
  exact ⟨hc.out.sub_continuousLinearMap _⟩

theorem penalty_decrement [hp : HasPositiveDefiniteHessianOn D F]
    (c : E) (t : ℝ) {x : E} (hx : x ∈ D) (hd : (hessian F x).det ≠ 0) :
    letI := penalty_posdef (F := F) (D := D) (ν := ν) c t
    λ[centralPathPenaltyObjective c F t; x | hx] =
      barrierPathFollowingResidualNorm F c t x hd := by
  letI := penalty_posdef (F := F) (D := D) (ν := ν) c t
  rw [NewtonDecrement.ofPosDefMem_def, penalty_gradient (ν := ν) c t hx, penalty_hessian (ν := ν) c t hx]
  rfl

end BarrierPathFollowingScheme
