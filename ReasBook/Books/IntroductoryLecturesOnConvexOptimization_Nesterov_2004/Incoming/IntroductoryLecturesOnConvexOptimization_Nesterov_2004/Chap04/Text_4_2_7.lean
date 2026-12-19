/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_2_7

/-! Text 4.2.7, [23]. The six conditioning identities are in the historical
module `Lemma_4_2_7`. These instances specialize the positive constants. -/

noncomputable section

open scoped DegreeConditioning

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
variable (x0 : E)

instance :
    HasPositiveIteratedFDerivLipschitzConstantOfDegree 2 (powerDistance (2 : ℝ) x0) := by
  constructor
  rw [powerDistance_two_lipschitzConstant]
  norm_num

instance :
    HasPositiveIteratedFDerivLipschitzConstantOfDegree 3 (powerDistance (3 : ℝ) x0) := by
  constructor
  rw [powerDistance_three_lipschitzConstant]
  norm_num
