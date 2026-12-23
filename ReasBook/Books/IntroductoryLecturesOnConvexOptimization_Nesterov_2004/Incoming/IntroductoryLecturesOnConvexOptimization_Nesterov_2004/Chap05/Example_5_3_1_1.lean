/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import ReasLib.Analysis.Convex.SelfConcordance.Quadratic

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Example_5_3_1_1.lean
Example 5.3.1.1 excludes affine functions of nonzero slope on all of `ℝ` from being
`ν`-self-concordant barriers. -/
#check (_root_.ConvexAnalysis.affine_not_isSelfConcordantBarrierOnWith :
  ∀ (α a : ℝ) (ν : NNReal), a ≠ 0 →
    ¬ _root_.ConvexAnalysis.IsSelfConcordantBarrierOnWith (Set.univ : Set ℝ) ν
      (fun x : ℝ ↦ α + a * x))
