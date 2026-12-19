/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_4
import ReasLib.Analysis.Convex.SelfConcordance.NegativeLog

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Example_5_3_1_3.lean
Example 5.3.1.3. The negative logarithm on the interior of the nonnegative ray is a
1-self-concordant barrier.
-/
#check (_root_.ConvexAnalysis.negLog_isSelfConcordantBarrierOnWith :
  _root_.ConvexAnalysis.IsSelfConcordantBarrierOnWith (Set.Ioi (0 : ℝ)) 1
    (fun x : ℝ ↦ -Real.log x))

/-- Example 5.3.1.3: the logarithmic barrier `x ↦ -log x`, defined on `(0, ∞)`, is a
`1`-self-concordant barrier for the nonnegative ray `{x : ℝ | 0 ≤ x}`. -/
theorem negLog_isSelfConcordantBarrierOnWith_nonnegativeRay :
    IsSelfConcordantBarrierOnWith (Set.Ioi (0 : ℝ)) 1 (fun x : ℝ ↦ -Real.log x) :=
  IsSelfConcordantBarrierOnWith.iff_canonical.mpr
    ConvexAnalysis.negLog_isSelfConcordantBarrierOnWith
