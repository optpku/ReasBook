/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_4

import ReasLib.Analysis.Convex.ContDiff.Real

open scoped ConvexC1

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Example_2_1_1_3.lean
Example 2.1.1.3 (1): the exponential function belongs to `𝓕¹(ℝ)`.
-/
#check (_root_.Real.convexC1On_exp : Real.exp ∈ 𝓕¹(Set.univ))

/- Example 2.1.1.3 (2): for every `p > 1`, the scalar function `t ↦ |t|^p` belongs to `𝓕¹(ℝ)`. -/
#check (_root_.Real.convexC1On_abs_rpow :
  ∀ (p : ℝ), 1 < p → (fun t : ℝ ↦ |t| ^ p) ∈ 𝓕¹(Set.univ))

/- Example 2.1.1.3 (3): the scalar function `t ↦ |t| - log (1 + |t|)` belongs to `𝓕¹(ℝ)`. -/
#check (_root_.Real.convexC1On_abs_sub_log_one_add_abs :
  (fun t : ℝ ↦ |t| - Real.log (1 + |t|)) ∈ 𝓕¹(Set.univ))
