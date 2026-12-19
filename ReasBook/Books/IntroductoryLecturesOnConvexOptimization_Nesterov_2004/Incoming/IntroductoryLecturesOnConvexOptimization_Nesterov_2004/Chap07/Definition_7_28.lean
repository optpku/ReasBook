/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Ellipsoid.Radius
import ReasLib.Analysis.Convex.Ellipsoid.Rounding

open Matrix
open scoped EllipsoidNotation PositiveDefMatrixNorm

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_28.lean
Definition 7.28. For a positive-definite real matrix `G`, the unit ball of the primal weighted
norm `x ↦ √⟪Gx, x⟫` is the affine ellipsoid `E(G⁻¹, 0)`.
-/
#check (_root_.mem_affineEllipsoid_inv_iff_norm_le_one :
  ∀ {n : ℕ} (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (x : EuclideanSpace ℝ (Fin n)),
    x ∈ E(G.1⁻¹, (0 : EuclideanSpace ℝ (Fin n))) ↔ ‖x‖[G] ≤ 1)

/- The signed hull from Definition 7.28 is the convex hull of the primal `G`-unit ball together
with the two points `±g`. -/
#check (_root_.rankOneUpdateAugmentedHull_inv_eq_convexHull_primalUnitBall :
  ∀ {n : ℕ} (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)),
    rankOneUpdateAugmentedHull G.1⁻¹ g =
      convexHull ℝ ({x : EuclideanSpace ℝ (Fin n) | ‖x‖[G] ≤ 1} ∪
        ({g, -g} : Set (EuclideanSpace ℝ (Fin n)))))

/- Definition 7.28 uses the primal weighted norm given by `positiveDefMatrixNorm`. -/
#check (_root_.positiveDefMatrixNorm :
  ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ), G.PosDef → Seminorm ℝ (EuclideanSpace ℝ (Fin n)))

/- The signed hull of the primal unit ball is `rankOneUpdateAugmentedHull G⁻¹ g`. -/
#check (_root_.rankOneUpdateAugmentedHull :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))

/- The rank-one interpolation is `centralSymmetricRoundingUpdatedMatrix G g α`,
with matrix `(1 - α) G + α ggᵀ`. -/
#check (_root_.centralSymmetricRoundingUpdatedMatrix :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
