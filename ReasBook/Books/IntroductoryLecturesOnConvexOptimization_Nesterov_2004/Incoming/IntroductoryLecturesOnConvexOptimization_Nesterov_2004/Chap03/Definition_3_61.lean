/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_56
import ReasLib.Analysis.Convex.Ellipsoid

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_61.lean
Definition 3.61 compares the volume of an affine ellipsoid with positive-definite shape
matrix contained in the ambient set against all such inscribed ellipsoids across all
centers. The fixed-center comparison in Chapter 5 only compares ellipsoids at a prescribed
center. -/
#check (_root_.AffineEllipsoid.IsMaxVolumeInscribed :
  ∀ {n : ℕ} (Ek : Set (EuclideanSpace ℝ (Fin n))) (H : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)), Prop)

/- An inscribed-ellipsoid center admits a shape matrix giving an ellipsoid of maximum volume. -/
#check (_root_.AffineEllipsoid.IsMaxVolumeCenter :
  ∀ {n : ℕ} (Ek : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)), Prop)

#check (_root_.AffineEllipsoid.isMaxVolumeCenter_iff :
  ∀ {n : ℕ} (Ek : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)),
    AffineEllipsoid.IsMaxVolumeCenter Ek y ↔
      ∃ H : Matrix (Fin n) (Fin n) ℝ, AffineEllipsoid.IsMaxVolumeInscribed Ek H y)
