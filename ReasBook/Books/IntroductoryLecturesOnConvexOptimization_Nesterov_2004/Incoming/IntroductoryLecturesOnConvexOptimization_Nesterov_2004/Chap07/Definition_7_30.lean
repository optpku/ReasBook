/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_28
import ReasLib.Analysis.Convex.Ellipsoid.PointHull

open Matrix
open scoped EllipsoidNotation PositiveDefMatrixNorm SupportFunction

/- For a positive-definite matrix `G` on `ℝⁿ` and a point `g ∈ ℝⁿ`, the one-sided hull
`C_g(G)` is the convex hull of `E(G⁻¹, 0)` and the singleton `{g}`. The weighted unit
ball `W₁(G) = E(G⁻¹, 0)` is the primal unit ball `{x | ‖x‖[G] ≤ 1}`.

The notation `ξ[Q]` comes from Definition 3.9. The support function of a convex hull of
a two-set union is the pointwise maximum of the two support functions, as in Lemma 3.3.
For `C_g(G)`, the singleton contributes `⟪g, x⟫` in direction `x`, so
`ξ[C_[g](G)] x = max (ξ[W₁(G)] x) ⟪g, x⟫`. The affine ellipsoid, weighted norm,
and radius-one membership presentations correspond to Lemma 3.2(7), Definition 7.23,
and Definition 7.28. -/

namespace OneSidedHullNotation

/- Source-facing Lean notation for the textbook weighted unit ball `W₁(G)` and one-sided hull
`C_g(G)`. -/
scoped notation:max "W₁(" G:arg ")" =>
  W[1](G.1⁻¹)

scoped notation:max "C_[" g:arg "](" G:arg ")" =>
  oneSidedEllipsoidHull G g

end OneSidedHullNotation

open scoped OneSidedHullNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_30.lean
The one-sided hull of the weighted unit ball and a point. -/
#check (_root_.oneSidedEllipsoidHull :
  ∀ {n : ℕ}, {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef} →
    EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.oneSidedEllipsoidHull_eq_convexHull :
  ∀ {n : ℕ} (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)),
    C_[g](G) = convexHull ℝ (W₁(G) ∪ ({g} : Set (EuclideanSpace ℝ (Fin n)))))

#check (_root_.centeredMatrixEllipsoid_inv_one_eq_primalUnitBall :
  ∀ {n : ℕ} (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}),
    W₁(G) = {x : EuclideanSpace ℝ (Fin n) | ‖x‖[G] ≤ 1})

#check (_root_.oneSidedEllipsoidHull_eq_convexHull_primalUnitBall :
  ∀ {n : ℕ} (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)),
    C_[g](G) = convexHull ℝ ({x : EuclideanSpace ℝ (Fin n) | ‖x‖[G] ≤ 1} ∪ {g}))

#check (_root_.SupportFunction.primal_oneSidedEllipsoidHull_eq_max :
  ∀ {n : ℕ} (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g x : EuclideanSpace ℝ (Fin n)),
    ξ[C_[g](G)] x = max (ξ[W₁(G)] x) (inner ℝ g x : EReal))
