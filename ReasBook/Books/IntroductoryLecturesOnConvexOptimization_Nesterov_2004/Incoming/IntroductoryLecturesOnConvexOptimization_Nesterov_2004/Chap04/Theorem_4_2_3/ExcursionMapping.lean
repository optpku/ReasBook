/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Algorithm_4_2_2
import ReasLib.Optimization.Algorithms.Newton.CubicMinimizer
import ReasLib.Optimization.Algorithms.Newton.CubicStability
import ReasLib.Analysis.Convex.Hessian.Operator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence of the selected minimizer and the cubic model equation
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

open scoped RealInnerProductSpace Gradient

open CubicComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {f : E → ℝ} {L : NNReal} {M : ℝ}

def modelChoice [FiniteDimensional ℝ E] (hf : f ∈ C22[L])
    (hc : ConvexOn ℝ Set.univ f) (hp : 0 < M) : CubicRegularizationMapping f M where
  toFun x := (exists_minimizer (hf.toHessianLipschitzOn isOpen_univ convex_univ) hc hp x).choose
  isMinOn x := (exists_minimizer (hf.toHessianLipschitzOn isOpen_univ convex_univ) hc hp x).choose_spec

theorem model_force (T : CubicRegularizationMapping f M) (hf : ContDiff ℝ 2 f) (x : E) :
    force (hessian f x) (M/2) (x-T x) = ∇ f x := by
  have ht := T.firstOrderOptimalityCondition x hf.contDiffAt
  rw [show T.toFun x-x = -(x-T.toFun x) by abel,map_neg,norm_neg,smul_neg] at ht
  unfold force
  change hessian f x (x-T.toFun x) + (M/2*‖x-T.toFun x‖) • (x-T.toFun x) = ∇ f x
  exact (sub_eq_zero.mp (show
    (hessian f x (x-T.toFun x) + (M/2*‖x-T.toFun x‖) • (x-T.toFun x))-∇ f x = 0 from by
      rw [← neg_eq_zero]
      convert ht using 1
      abel))

theorem chosen (T : CubicRegularizationMapping f M) (hf : ContDiff ℝ 2 f)
    (hc : ConvexOn ℝ Set.univ f) (hm : 0 < M)
    (x z : E) (hz : force (hessian f x) (M/2) (x-z) = ∇ f x) : T x = z := by
  have hp := (convexOn_iff_hessian_quadratic_form_nonneg isOpen_univ convex_univ
    hf.contDiffOn).mp hc x (Set.mem_univ x)
  have he := (force_injective hp (show 0 < M/2 by positivity))
    ((model_force T hf x).trans hz.symm)
  exact sub_right_injective he

end AcceleratedCubic.Excursion
