/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_6
import ReasLib.Analysis.Matrix.NeumannSeries

-- The matrix norm laws `IsMatrixNorm` and `MatrixNormSubmultiplicative` are checked in
-- `Definition_1_2_2`. The perturbation theorem checked in `Theorem_1_2_6.lean` is
-- stated in `ReasLib.Analysis.Matrix.NeumannSeries` as
-- `Matrix.isUnit_and_matrixNorm_inv_le_of_sub_le`.

/-
Chapter01 Exercise 1.7

Recall-only entry: this exercise asks for Theorem 1.2.6, whose owner declaration is
`Matrix.isUnit_and_matrixNorm_inv_le_of_sub_le`.
-/
#check Matrix.isUnit_and_matrixNorm_inv_le_of_sub_le
