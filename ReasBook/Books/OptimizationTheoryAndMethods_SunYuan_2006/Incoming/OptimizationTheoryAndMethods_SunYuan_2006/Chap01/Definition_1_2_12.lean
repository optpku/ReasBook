/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Abs
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_11
import ReasLib.LinearAlgebra.Matrix.DiagonalDominance.Basic

open scoped BigOperators

-- Semantic recall: `Matrix.IsSubsetIrreducible` from Definition 1.2.11 is the
-- source-facing irreducibility owner used below, and
-- `det_ne_zero_of_sum_row_lt_diag` in `Mathlib.LinearAlgebra.Matrix.Gershgorin`
-- uses the exact strict rowwise inequality defining strict diagonal dominance.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_12.lean
A square matrix is diagonally dominant when, in each row, the sum of the absolute values of the
off-diagonal entries is bounded by the absolute value of the diagonal entry. Strict diagonal
dominance makes this inequality strict in every row. Irreducible diagonal dominance requires
diagonal dominance, subset irreducibility, and a strict inequality in at least one row.
Specializing to `Matrix (Fin n) (Fin n) ℝ` recovers the textbook notions. -/
#check (@_root_.Matrix.IsDiagonallyDominant :
  ∀ {ι R : Type _} [Fintype ι] [DecidableEq ι] [AddCommGroup R] [LinearOrder R],
    Matrix ι ι R → Prop)

#check (@_root_.Matrix.isDiagonallyDominant_iff :
  ∀ {ι R : Type _} [Fintype ι] [DecidableEq ι] [AddCommGroup R] [LinearOrder R]
    {A : Matrix ι ι R},
    A.IsDiagonallyDominant ↔ ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| ≤ |A i i|)

#check (@_root_.Matrix.IsStrictlyDiagonallyDominant :
  ∀ {ι R : Type _} [Fintype ι] [DecidableEq ι] [AddCommGroup R] [LinearOrder R],
    Matrix ι ι R → Prop)

#check (@_root_.Matrix.isStrictlyDiagonallyDominant_iff :
  ∀ {ι R : Type _} [Fintype ι] [DecidableEq ι] [AddCommGroup R] [LinearOrder R]
    {A : Matrix ι ι R},
    A.IsStrictlyDiagonallyDominant ↔ ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|)

#check (@_root_.Matrix.IsIrreduciblyDiagonallyDominant :
  ∀ {ι R : Type _} [Fintype ι] [DecidableEq ι] [AddCommGroup R] [LinearOrder R],
    Matrix ι ι R → Prop)

#check (@_root_.Matrix.isIrreduciblyDiagonallyDominant_iff :
  ∀ {ι R : Type _} [Fintype ι] [DecidableEq ι] [AddCommGroup R] [LinearOrder R]
    (A : Matrix ι ι R),
    A.IsIrreduciblyDiagonallyDominant ↔
      A.IsDiagonallyDominant ∧ A.IsSubsetIrreducible ∧
        ∃ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|)
