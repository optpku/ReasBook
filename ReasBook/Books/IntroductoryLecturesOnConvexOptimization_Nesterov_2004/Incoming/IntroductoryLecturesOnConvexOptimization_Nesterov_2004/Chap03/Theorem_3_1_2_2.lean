/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5
import ReasLib.Analysis.Convex.ClosedWithTopFunction.Affine

universe u v

/- The chapter's closed-convex affine pullback extends to continuous affine maps between real
modules equipped with topologies. The predicate `ClosedConvexOn` records finiteness on the
feasible set and closedness and convexity of the constrained epigraph. Under precomposition
with `g`, that epigraph is the preimage along `(x, t) ↦ (g x, t)`. -/
#check (@_root_.ClosedConvexOn.comp_continuousAffineMap :
  ∀ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    {S : Set Y} {φ : Y → WithTop ℝ},
    ClosedConvexOn S φ →
    ∀ (g : X →ᴬ[ℝ] Y), ClosedConvexOn (g ⁻¹' S) (φ ∘ g))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_2_2.lean
Theorem 3.1.2.2. If `φ` is closed and convex on `S ⊆ ℝᵐ` and `g : ℝⁿ → ℝᵐ` is affine,
then `x ↦ φ (g x)` is closed and convex on `{x | g x ∈ S}`. Every such affine map is
continuous, so this is the Euclidean specialization of the continuous affine pullback. -/
#check (@_root_.ClosedConvexOn.comp_affineMap :
  ∀ {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → WithTop ℝ},
    ClosedConvexOn S φ →
    ∀ (g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)),
      ClosedConvexOn (g ⁻¹' S) (φ ∘ g))
