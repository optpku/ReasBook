/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileGradient
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileConvex
import ReasLib.Analysis.Convex.Hessian.Operator
import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexity and a Lipschitz Hessian in operator norm
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Gradient RealInnerProductSpace

theorem hessian_eq : hessian object = mat := by
  funext p
  rw [hessian_def,gradient_eq]
  exact (grad_rate p).fderiv

theorem pairing (p u : Plane) :
    ⟪hessian object p u, u⟫ =
      (jet p).xx*(u 0)^2+2*(jet p).xy*u 0*u 1+(jet p).yy*(u 1)^2 := by
  rw [hessian_eq,mat,inner_eq,matrix_first,matrix_second]
  ring

theorem convex : ConvexOn ℝ Set.univ object := by
  apply (convexOn_iff_hessian_quadratic_form_nonneg isOpen_univ convex_univ
    regular.contDiffOn).mpr
  intro p _ u
  rw [pairing]
  exact field_psd (p 0) (p 1) (u 0) (u 1)

theorem norm_bound (p q u : Plane) :
    |⟪(hessian object p-hessian object q) u, u⟫| ≤ ‖p-q‖*‖u‖^2 := by
  rw [sub_apply,inner_sub_left,pairing,pairing,norm_sq u]
  have hq := quadratic (coord_diff p q 0) (coord_diff p q 1)
    (by rw [← norm_radius,← norm_radius]; exact abs_norm_sub_norm_le p q) (u 0) (u 1)
  unfold jet
  rw [abs_le] at hq ⊢
  constructor <;> linarith only [hq.1,hq.2]

theorem unit_lipschitz : object ∈ C22[1] := by
  apply HasLipschitzContinuousHessian.of_contDiff_two_of_hessian_quadratic_sub_le regular
  intro p q u
  simpa only [NNReal.coe_one,one_mul] using norm_bound p q u

end Profile

end AcceleratedCubic.Excursion
