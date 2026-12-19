/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_1
import ReasLib.Analysis.Matrix.PosSemidefCone

open scoped RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_4_3.lean
Definition 5.4.4.3: the cone `𝕊ⁿ₊` of positive semidefinite real symmetric `n × n` matrices
is the canonical subset of the symmetric carrier `𝕊^n` cut out by `Matrix.PosSemidef`. -/
#check (_root_.positiveSemidefiniteCone : ∀ n : ℕ, Set (𝕊^n))
