/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Abs
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_11
import ReasLib.LinearAlgebra.Matrix.DiagonalDominance.Basic

open scoped BigOperators

-- Semantic recall: `Matrix.IsSubsetIrreducible` from Definition 1.2.11 is the
-- source-facing irreducibility owner used below, and
-- `det_ne_zero_of_sum_row_lt_diag` in `Mathlib.LinearAlgebra.Matrix.Gershgorin`
-- uses the exact strict rowwise inequality defining strict diagonal dominance.

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup R] [LinearOrder R]

#check @_root_.Matrix.IsDiagonallyDominant

#check @_root_.Matrix.isDiagonallyDominant_iff

#check @_root_.Matrix.IsStrictlyDiagonallyDominant

#check @_root_.Matrix.isStrictlyDiagonallyDominant_iff

#check @_root_.Matrix.IsIrreduciblyDiagonallyDominant

end Matrix
