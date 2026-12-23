/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_3_2
import ReasLib.Analysis.Matrix.PenaltyShift
import ReasLib.Optimization.EqualityConstrained.QuadraticPenalty

open Matrix

-- Domain-style sampling for this file:
-- * primary domain: equality-constrained quadratic forms and positive-definite penalty shifts.
-- * core/canonical owners inspected: `Matrix.PosDef`,
--   `Matrix.PosDef.of_dotProduct_mulVec_pos`, and `Matrix.posDef_iff_dotProduct_mulVec`.
-- * project owner inspected for the null-space layer: Chapter 9 `IsReducedNullMatrix`, which
--   packages the source condition that a matrix `Z` parametrizes `ker Aᵀ`.
-- * layer triage:
--   - source-facing: positivity of the quadratic form `d ↦ dotProduct d (H.mulVec d)` on
--     `ker Aᵀ`, and the conclusion that a penalty shift `H + σ A Aᵀ` is positive definite.
--   - core/canonical: `Matrix.PosDef`.
--   - bridge/view: the reduced-null-space basis API `IsReducedNullMatrix`.
-- * primitive data vs derived API: the primitive data here are only `H`, `A`, symmetry of `H`,
--   and positivity on `ker Aᵀ`; the reduced-null-space formulation is derived bridge API.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Lemma_10_1_1.lean
Chapter 10, Lemma 10.1.1. Strict positivity on nonzero vectors in `ker Aᵀ`
gives a nonnegative penalty shift that makes a symmetric matrix positive definite.
-/
#check (_root_.Matrix.exists_nonneg_penalty_posDef_of_posOn_transposeKer :
  ∀ {n m : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ),
    H.IsSymm →
      (∀ d : Fin n → ℝ, d ≠ 0 → Aᵀ.mulVec d = 0 → 0 < dotProduct d (H.mulVec d)) →
      ∃ σ : ℝ, 0 ≤ σ ∧ (H + σ • (A * Aᵀ)).PosDef)

#check (_root_.Matrix.posOn_transposeKer_of_reducedHessian_posDef :
  ∀ {n m k : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ),
    IsReducedNullMatrix A Z →
      (Zᵀ * H * Z).PosDef →
      ∀ d : Fin n → ℝ, d ≠ 0 → Aᵀ.mulVec d = 0 → 0 < dotProduct d (H.mulVec d))

#check (_root_.Matrix.exists_nonneg_penalty_posDef_of_reducedHessian_posDef :
  ∀ {n m k : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ),
    H.IsSymm →
      IsReducedNullMatrix A Z →
      (Zᵀ * H * Z).PosDef →
      ∃ σ : ℝ, 0 ≤ σ ∧ (H + σ • (A * Aᵀ)).PosDef)
