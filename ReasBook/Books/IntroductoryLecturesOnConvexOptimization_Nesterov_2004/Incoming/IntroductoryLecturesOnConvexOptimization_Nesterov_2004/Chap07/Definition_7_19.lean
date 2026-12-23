/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_1
import ReasLib.Analysis.Matrix.Spectrum

open scoped BigOperators RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_19.lean
Definition 7.19: `Q₂` is the set of real symmetric `n × n` matrices whose eigenvalues,
counted with multiplicity, satisfy `∑ i, |λ_i(X)| ≤ 1`. -/
#check (_root_.symmetricSchattenOneUnitBall : (n : ℕ) → Set (𝕊^n))

#check (_root_.mem_symmetricSchattenOneUnitBall_iff :
  ∀ {n : ℕ} (X : 𝕊^n), X ∈ symmetricSchattenOneUnitBall n ↔
    ∑ i : Fin n, |RealSymmetricMatrixSpace.eigenvalues X i| ≤ (1 : ℝ))
