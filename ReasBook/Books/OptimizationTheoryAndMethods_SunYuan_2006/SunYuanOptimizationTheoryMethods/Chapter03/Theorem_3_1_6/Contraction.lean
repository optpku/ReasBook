/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_6
import ReasLib.Optimization.LineSearch.SteepestContraction

/-- Sun–Yuan 3.1.6 in the stronger eventual one-step sense. Only the lower
curvature bound at the limit is needed once convergence is known. -/
theorem steepestDescent_eventuallyLinear
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : ℕ → E) (α : ℕ → ℝ) (z : E)
    {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hf : ContDiffOn ℝ 2 f (Metric.ball z ε))
    (hl : HasHessianLowerBoundOn (Metric.ball z ε) f m)
    (hs : IsSteepestDescentSequence f x α)
    (hx : Filter.Tendsto x Filter.atTop (nhds z)) :
    HasEventuallyLinearConvergenceTo x z := by
  have hz : HasFDerivAt f 0 z :=
    stationary_of_tendsto_steepestDescent_of_contDiffOnBall f x α z hε hf hs hx
  have hg : gradient f z = 0 := by simp [gradient, hz.fderiv]
  refine eventuallyLinear_steepestDescent_of_coercive_hessian (α := α)
    (hf.contDiffAt (Metric.ball_mem_nhds _ hε)) hg hm ?_ hx ?_
  · intro v
    rw [hessian_apply_inner]
    exact hl z (Metric.mem_ball_self hε) v
  · exact Filter.Eventually.of_forall fun k => ⟨(hs k).1, (hs k).2.trans
      (steepestDescentStep_eq f _ _)⟩
