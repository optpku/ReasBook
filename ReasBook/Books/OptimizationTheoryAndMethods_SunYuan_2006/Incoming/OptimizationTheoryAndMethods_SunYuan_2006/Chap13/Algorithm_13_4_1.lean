/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import SunYuanOptimizationTheoryMethods.Chapter01.Exercise_1_5
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_3_2
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_1
import ReasLib.Optimization.Algorithms.TrustRegion.NullSpace

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap13/Algorithm_13_4_1.lean
Chapter 13, Algorithm 13.4.1. The recorded null-space trust-region run specifies the
stopping residual, penalty test and reset, actual and predicted reductions, trial-step
bounds, point acceptance, and radius choice for an equality-constrained problem.
-/
#check (_root_.NullSpaceTrustRegionMethod : ℕ → ℕ → ℕ → Type)
