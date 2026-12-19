/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_2_4
import ReasLib.Optimization.CubicChain.Smoothness

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Proposition_4_3_2.lean
Proposition 4.3.2. For `k ≤ n`, the hard-instance objective `fk hkn` has globally
`8 * √2`-Lipschitz Hessian in the `C22` sense. The bound includes the degenerate cases
`k = 0` and `k = 1`.
-/
#check (_root_.fk_mem_C22 :
  ∀ {n k : ℕ} (hkn : k ≤ n), fk hkn ∈ C22[⟨8 * Real.sqrt 2, by positivity⟩])
