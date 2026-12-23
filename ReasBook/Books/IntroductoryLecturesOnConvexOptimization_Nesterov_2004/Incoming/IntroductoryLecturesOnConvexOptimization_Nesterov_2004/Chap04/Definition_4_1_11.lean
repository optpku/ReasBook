/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Calculus.TriangularTransformation

open EuclideanSpace (TriangularTransformation)
open EuclideanSpace.TriangularTransformation (HigherCoord previousCoordinates)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_1_11.lean
A triangular transformation fixes the first coordinate and adds to each higher coordinate
a differentiable correction depending only on the strictly earlier coordinates. The induced
map is applied explicitly through `toFun`.
-/
#check (_root_.EuclideanSpace.TriangularTransformation : ℕ → Type)

#check (_root_.EuclideanSpace.TriangularTransformation.HigherCoord : ℕ → Type)

#check (_root_.EuclideanSpace.TriangularTransformation.correction :
  ∀ {n : ℕ} (u : TriangularTransformation n) (i : HigherCoord n),
    EuclideanSpace ℝ (Fin i.1) → ℝ)

#check (_root_.EuclideanSpace.TriangularTransformation.differentiable_correction :
  ∀ {n : ℕ} (u : TriangularTransformation n) (i : HigherCoord n),
    Differentiable ℝ (u.correction i))

#check (_root_.EuclideanSpace.TriangularTransformation.previousCoordinates :
  ∀ {n : ℕ}, EuclideanSpace ℝ (Fin n.succ) →
    (i : HigherCoord n) → EuclideanSpace ℝ (Fin i.1))

#check (_root_.EuclideanSpace.TriangularTransformation.previousCoordinates_apply :
  ∀ {n : ℕ} (x : EuclideanSpace ℝ (Fin n.succ)) (i : HigherCoord n) (j : Fin i.1),
    previousCoordinates x i j = x (Fin.castLT j (lt_trans j.2 i.1.2)))

#check (_root_.EuclideanSpace.TriangularTransformation.toFun :
  ∀ {n : ℕ}, TriangularTransformation n →
    EuclideanSpace ℝ (Fin n.succ) → EuclideanSpace ℝ (Fin n.succ))

#check (_root_.EuclideanSpace.TriangularTransformation.toFun_apply_zero :
  ∀ {n : ℕ} (u : TriangularTransformation n) (x : EuclideanSpace ℝ (Fin n.succ)),
    u.toFun x 0 = x 0)

#check (_root_.EuclideanSpace.TriangularTransformation.toFun_apply_higherCoord :
  ∀ {n : ℕ} (u : TriangularTransformation n) (x : EuclideanSpace ℝ (Fin n.succ))
    (i : HigherCoord n),
    u.toFun x i.1 = x i.1 + u.correction i (previousCoordinates x i))

#check (_root_.EuclideanSpace.TriangularTransformation.toFun_apply_succ :
  ∀ {n : ℕ} (u : TriangularTransformation n) (x : EuclideanSpace ℝ (Fin n.succ))
    (i : Fin n),
    u.toFun x i.succ = x i.succ +
      u.correction ⟨i.succ, Fin.succ_ne_zero i⟩
        (previousCoordinates x ⟨i.succ, Fin.succ_ne_zero i⟩))
