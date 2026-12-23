/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_2_2
import ReasLib.Analysis.Convex.ClosedWithTopFunction.Affine

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_6.lean
Theorem 3.1.6. If `φ` is closed and convex on `S ⊆ ℝᵐ`, then `x ↦ φ (A x + b)` is
closed and convex on `{x ∈ ℝⁿ | A x + b ∈ S}`. The map `x ↦ A x + b` is affine,
so `ClosedConvexOn.comp_affineMap` applies. Every Euclidean affine map is continuous,
which makes the textbook boundedness hypothesis unnecessary for this pullback. -/
#check (@_root_.ClosedConvexOn.comp_linearMap_add :
  ∀ {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → WithTop ℝ},
    ClosedConvexOn S φ →
    ∀ (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (b : EuclideanSpace ℝ (Fin m)),
      ClosedConvexOn {x : EuclideanSpace ℝ (Fin n) | A x + b ∈ S}
        (fun x ↦ φ (A x + b)))
