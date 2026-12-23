/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance.NegativeLog

noncomputable section

/-- The negative logarithm on the positive real ray is standard self-concordant
in the line-derivative formulation. -/
instance negLog_isStandardSelfConcordantOn :
    IsStandardSelfConcordantOn (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -Real.log x) := by
  refine ⟨isOpen_Ioi, ?_, strictConcaveOn_log_Ioi.concaveOn.neg, ?_⟩
  · intro x hx
    have hx0 : 0 < x := hx
    exact (Real.contDiffAt_log.2 hx0.ne').neg.contDiffWithinAt
  · intro x hx u
    simpa using (ConvexAnalysis.abs_negLog_thirdDirectionalDerivative_eq (u := u) hx).le

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Example_5_1_3.lean
Example 5.1.3. The univariate logarithmic barrier `x ↦ -log x` on `(0, ∞)` is
standard self-concordant. The Hessian and scalar directional derivative formulas
give the local norm and the cubic bound. The barrier parameter inequality is
treated in the separate self-concordant barrier refinement. -/
#check (_root_.negLog_isStandardSelfConcordantOn :
  IsStandardSelfConcordantOn (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -Real.log x))
