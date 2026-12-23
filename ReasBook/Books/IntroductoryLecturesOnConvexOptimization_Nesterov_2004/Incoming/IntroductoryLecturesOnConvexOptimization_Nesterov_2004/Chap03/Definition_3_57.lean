/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_7
import ReasLib.Analysis.Convex.Ellipsoid.CenterCut

open Matrix
open scoped EllipsoidNotation

/-
The half-ellipsoid `E₊` is the closed center cut of the affine ellipsoid `E(H, xBar)`.
`ReasLib.Analysis.Convex.Ellipsoid.CenterCut` provides the cut and its membership criteria.
`ReasLib.Analysis.Convex.Ellipsoid` provides the ambient ellipsoid and its inverse quadratic
inequality, using Mathlib's `Matrix.toEuclideanLin` for the matrix action on Euclidean space.
-/

#check (_root_.centerCutEllipsoid :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (xBar g : EuclideanSpace ℝ (Fin n)),
    Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.mem_centerCutEllipsoid_iff :
  ∀ {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {xBar g x : EuclideanSpace ℝ (Fin n)},
    x ∈ E₊(H, xBar, g) ↔
      x ∈ E(H, xBar) ∧ inner ℝ g (x - xBar) ≤ 0)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_57.lean
The textbook criterion expands ellipsoid membership into the defining quadratic inequality and
uses the reversed displacement in the halfspace condition. The inequality
`inner ℝ g (x - xBar) ≤ 0` is equivalent to `0 ≤ inner ℝ g (xBar - x)`. -/
#check (_root_.mem_centerCutEllipsoid_iff_quadratic :
  ∀ {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {xBar g x : EuclideanSpace ℝ (Fin n)},
    x ∈ E₊(H, xBar, g) ↔
      inner ℝ ((H⁻¹).toEuclideanLin (x - xBar)) (x - xBar) ≤ 1 ∧
        0 ≤ inner ℝ g (xBar - x))
