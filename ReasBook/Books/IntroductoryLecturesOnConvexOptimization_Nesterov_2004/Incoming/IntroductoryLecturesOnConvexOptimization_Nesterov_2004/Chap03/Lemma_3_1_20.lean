/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Ellipsoid.Support

/-
The textbook ellipsoid `E(H, x̄)` is `affineEllipsoid H x̄` in
`ReasLib.Analysis.Convex.Ellipsoid`. For a real positive-definite matrix `A` and a
Euclidean direction `c`, the image of the centered ellipsoid `affineEllipsoid A⁻¹ 0`
under `x ↦ inner ℝ c x` has greatest element `Real.sqrt (inner ℝ c ((A⁻¹).toEuclideanLin c))`.
The maximum-attainment theorem lives in `ReasLib.Analysis.Convex.Ellipsoid.Support`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_20.lean
The inner-product pairing attains its greatest value on the centered ellipsoid. -/
#check (_root_.isGreatest_inner_image_centeredEllipsoid :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (c : EuclideanSpace ℝ (Fin n)),
    IsGreatest
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' affineEllipsoid A⁻¹ 0)
      (Real.sqrt (inner ℝ c ((A⁻¹).toEuclideanLin c))))

/-
The supremum reformulation of Lemma 3.1.20 follows from maximum attainment by
`IsGreatest.csSup_eq`, which identifies the greatest element of the image with its supremum. -/
#check (IsGreatest.csSup_eq :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)},
    IsGreatest
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' affineEllipsoid A⁻¹ 0)
      (Real.sqrt (inner ℝ c ((A⁻¹).toEuclideanLin c))) →
    sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' affineEllipsoid A⁻¹ 0) =
      Real.sqrt (inner ℝ c ((A⁻¹).toEuclideanLin c)))
