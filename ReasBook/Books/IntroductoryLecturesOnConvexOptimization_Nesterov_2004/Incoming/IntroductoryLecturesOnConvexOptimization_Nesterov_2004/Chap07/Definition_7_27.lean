/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_26
import ReasLib.Analysis.Convex.Ellipsoid.Rounding

open scoped EllipsoidNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_27.lean
Definition 7.27. For a set `C` in `ℝⁿ`, a shape matrix `G`, and a center `v`, the unit
ellipsoid `W[1](v, G)` is a `β`-rounding of `C` when it is contained in `C` and `C` is
contained in the outer ellipsoid `W[β](v, G)`. The inner field of `IsBetaRounding` uses the
affine ellipsoid `E(G, v)`. The radius-one equality from the shared Radius module identifies
it with `W[1](v, G)`, so the predicate supplies the inner containment in either form. The
centered case underlies the ellipsoidal rounding of Definition 7.29.
-/
#check (@_root_.IsBetaRounding :
  ∀ {n : ℕ}, Set (EuclideanSpace ℝ (Fin n)) → ℝ → Matrix (Fin n) (Fin n) ℝ →
    EuclideanSpace ℝ (Fin n) → Prop)

#check (@_root_.IsBetaRounding.unit_matrixEllipsoid_subset :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {v : EuclideanSpace ℝ (Fin n)},
    IsBetaRounding C β G v → W[1](v, G) ⊆ C)

#check (@_root_.IsBetaRounding.toFact :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {v : EuclideanSpace ℝ (Fin n)},
    IsBetaRounding C β G v → Fact (W[1](v, G) ⊆ C ∧ C ⊆ W[β](v, G)))
