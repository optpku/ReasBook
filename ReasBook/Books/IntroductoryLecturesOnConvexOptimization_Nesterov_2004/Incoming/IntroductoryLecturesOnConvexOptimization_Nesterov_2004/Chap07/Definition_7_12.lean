/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_20
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_3_4
import ReasLib.Analysis.Matrix.EuclideanSeminorm

open scoped BigOperators Matrix

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_12.lean
The Euclidean seminorm induced by a rectangular matrix. -/
#check (_root_.Matrix.euclideanSeminorm :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → Seminorm ℝ (EuclideanSpace ℝ (Fin n)))

#check (_root_.Matrix.euclideanSeminorm_apply :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)),
    A.euclideanSeminorm x = ‖A.toEuclideanLin x‖)

#check (_root_.Matrix.euclideanSeminorm_isNorm :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), Function.Injective A.toEuclideanLin →
    Seminorm.IsNorm A.euclideanSeminorm)

#check (_root_.Matrix.euclideanSeminorm_eq_zero_iff :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), Function.Injective A.toEuclideanLin →
    ∀ {x : EuclideanSpace ℝ (Fin n)}, A.euclideanSeminorm x = 0 ↔ x = 0)

#check (_root_.Matrix.euclideanSeminorm_eq_sqrt_gram :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)),
    A.euclideanSeminorm x = Real.sqrt (inner ℝ ((A.transpose * A).toEuclideanLin x) x))

#check (_root_.Matrix.euclideanSeminorm_eq_sqrt_sum_row_pairings :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)),
    A.euclideanSeminorm x = Real.sqrt (∑ i : Fin m, (A i ⬝ᵥ x.ofLp) ^ (2 : ℕ)))

#check (_root_.Matrix.dualNorm_euclideanSeminorm_eq_sqrt_inverse_gram :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.toEuclideanLin) (g : EuclideanSpace ℝ (Fin n)),
    @Seminorm.dualNorm _ _ _ A.euclideanSeminorm _ (A.euclideanSeminorm_isNorm hA) g =
      Real.sqrt (inner ℝ g (((A.transpose * A)⁻¹).toEuclideanLin g)))
