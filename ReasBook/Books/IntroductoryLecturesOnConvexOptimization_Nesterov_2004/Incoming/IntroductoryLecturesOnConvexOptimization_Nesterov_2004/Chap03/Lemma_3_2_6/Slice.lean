/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_54
import ReasLib.Analysis.Convex.CoordinateFiber

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_2_6/Slice.lean -/
#check (_root_.coordinateReplace :
  ∀ {n : ℕ} (i0 : Fin n) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
    EuclideanSpace ℝ (Fin n))

#check (_root_.coordinateReplace_apply :
  ∀ {n : ℕ} (i0 : Fin n) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (j : Fin n),
    coordinateReplace i0 y t j = if j = i0 then t else y.ofLp j)

#check (_root_.EuclideanSpace.lineMap_coordinateReplace_apply :
  ∀ {n : ℕ} (i0 : Fin n) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
    (AffineMap.lineMap (coordinateReplace i0 y 0) (coordinateReplace i0 y 1)) t =
      coordinateReplace i0 y t)

#check (_root_.convex_coordinateFiber :
  ∀ {n : ℕ} (i0 : Fin n) (y : EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_convex : Convex ℝ U),
    Convex ℝ {t : ℝ | coordinateReplace i0 y t ∈ U})

#check (_root_.EuclideanSpace.coordinateReplace_smul_add :
  ∀ {n : ℕ} (i0 : Fin n) (y z : EuclideanSpace ℝ (Fin n)) (s t a b : ℝ),
    coordinateReplace i0 (a • y + b • z) (a • s + b • t) =
      a • coordinateReplace i0 y s + b • coordinateReplace i0 z t)

#check (_root_.convex_firstCoordinateSupport :
  ∀ {n : ℕ} (i0 : Fin n) {U : Set (EuclideanSpace ℝ (Fin n))} (hU_convex : Convex ℝ U),
    Convex ℝ {t : ℝ | ∃ y : EuclideanSpace ℝ (Fin n), coordinateReplace i0 y t ∈ U})
