/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.InnerProductSpace.MetricProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

-- Semantic recall hits verified for this item:
-- `exists_norm_eq_iInf_of_complete_convex`, `norm_eq_iInf_iff_real_inner_le_zero`.

universe u

section NearestPoint

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_20.lean
Chapter01 Theorem 1.3.20 (1). In the textbook's ℝ^n setting, the query point is taken
outside the set. The nearest-point statement also holds for points in the set and
uses the intrinsic setting of a complete real inner product space. -/
#check (_root_.Set.existsUnique_norm_sub_eq_iInf :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (S : Set F) (hS_nonempty : S.Nonempty) (hS_closed : IsClosed S) (hS_convex : Convex ℝ S)
    (y : F), ∃! xbar : F, xbar ∈ S ∧ ‖y - xbar‖ = ⨅ x : S, ‖y - x‖)

end NearestPoint

section VariationalCharacterization

/- Chapter01 Theorem 1.3.20 (2): this is exactly the canonical mathlib minimizer
characterization for convex subsets of a real inner product space. -/
#check (_root_.norm_eq_iInf_iff_real_inner_le_zero :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : Set F} (hS_convex : Convex ℝ S) {y p : F} (hp : p ∈ S),
    (‖y - p‖ = ⨅ x : S, ‖y - x‖) ↔ ∀ x ∈ S, inner ℝ (y - p) (x - p) ≤ 0)

end VariationalCharacterization
