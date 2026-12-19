/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import ReasLib.Analysis.Convex.Hessian.SecondDerivative
import ReasLib.Analysis.Convex.StrongConvex.Hessian

-- Semantic recall: `lean_leansearch` surfaced the canonical `gradient` and `iteratedFDeriv`
-- APIs; local Chapter 1 now packages gradient monotonicity through Definition 1.3.15 and keeps
-- the Hessian side in the explicit quadratic-form language `(iteratedFDeriv ℝ 2 f x) ![u, u]`.

-- The textbook states these criteria on ℝⁿ for nonempty open convex sets.
-- The Lean statements use a complete real inner product space and omit the
-- redundant nonemptiness assumption.

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_17.lean
Chapter01 Theorem 1.3.17 (1). -/
#check (_root_.innerMonotoneOn_gradient_iff_iteratedFDeriv_nonneg :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ},
    IsOpen S → Convex ℝ S → ContDiffOn ℝ 2 f S →
      (InnerMonotoneOn (fun x : S ↦ gradient f x) Set.univ ↔
        ∀ x ∈ S, ∀ u : E, 0 ≤ (iteratedFDeriv ℝ 2 f x) ![u, u]))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_17.lean
Chapter01 Theorem 1.3.17 (2). -/
#check (_root_.innerStrictMonotoneOn_gradient_of_iteratedFDeriv_pos :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ},
    IsOpen S → Convex ℝ S → ContDiffOn ℝ 2 f S →
      (∀ x ∈ S, ∀ u : E, u ≠ 0 → 0 < (iteratedFDeriv ℝ 2 f x) ![u, u]) →
      InnerStrictMonotoneOn (fun x : S ↦ gradient f x) Set.univ)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_17.lean
Chapter01 Theorem 1.3.17 (3). -/
#check (_root_.innerStrongMonotoneOn_gradient_iff_iteratedFDeriv_uniformly_pos :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ},
    IsOpen S → Convex ℝ S → ContDiffOn ℝ 2 f S →
      (InnerStrongMonotoneOn (fun x : S ↦ gradient f x) Set.univ ↔
        ∃ c > 0, ∀ x ∈ S, ∀ u : E,
          c * ‖u‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f x) ![u, u]))
