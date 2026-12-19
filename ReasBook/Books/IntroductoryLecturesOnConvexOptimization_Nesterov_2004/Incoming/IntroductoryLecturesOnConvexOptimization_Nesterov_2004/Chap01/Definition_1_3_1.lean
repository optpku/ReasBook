/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.InnerProductSpace.ClosedBox

export EuclideanSpace (zeroOneBox mem_zeroOneBox_iff zeroOneBox_zero_mem)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_3_1.lean
Definition 1.3.1 defines the textbook box `B_n = [0,1]^n` in `ℝⁿ` by requiring each
coordinate to belong to the scalar closed interval `[0,1]`. -/
#check (_root_.EuclideanSpace.zeroOneBox : (n : ℕ) → Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.EuclideanSpace.mem_zeroOneBox_iff :
  ∀ {n : ℕ} {x : EuclideanSpace ℝ (Fin n)},
    x ∈ EuclideanSpace.zeroOneBox n ↔ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1)

#check (_root_.EuclideanSpace.zeroOneBox_zero_mem :
  ∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin n)) ∈ EuclideanSpace.zeroOneBox n)
