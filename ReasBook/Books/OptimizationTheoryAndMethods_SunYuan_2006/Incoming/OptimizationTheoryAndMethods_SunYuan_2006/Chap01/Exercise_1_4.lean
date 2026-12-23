/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_6
import ReasLib.Analysis.Matrix.NeumannSeries

/-
Chapter01 Exercise 1.4

Domain sampling for this item:
- primitive data: a matrix norm `N : Matrix (Fin n) (Fin n) ℝ → ℝ`, its matrix-norm hypothesis
  `IsMatrixNorm N`, its submultiplicativity hypothesis `MatrixNormSubmultiplicative N`, and the
  perturbation data `A`, `B`, `α`, `β`;
- matrix norm laws: `IsMatrixNorm` and `MatrixNormSubmultiplicative` are defined in
  `ReasLib.Analysis.Matrix.Norm` and checked in `Definition_1_2_2.lean`;
- derived API already available upstream:
  `Matrix.isUnit_and_matrixNorm_inv_le_of_sub_le`,
  `Matrix.isUnit_of_matrixNorm_sub_le`,
  `Matrix.matrixNorm_inv_le_of_sub_le`
  from `ReasLib.Analysis.Matrix.NeumannSeries`, as checked in `Theorem_1_2_6.lean`.

This exercise is therefore recall-only: the source-facing inverse-norm estimate `(1.2.45)` is
already stated canonically by `Matrix.matrixNorm_inv_le_of_sub_le`, so this file keeps no
parallel local matrix-norm owners and no renamed wrapper theorem.
-/

#check Matrix.matrixNorm_inv_le_of_sub_le
