/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.EuclideanSubgradient
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import ReasLib.Optimization.Algorithms.Subgradient.SpaceDilation
import Mathlib.Tactic.Recall

noncomputable section

section

variable {n : ℕ}

open Chapter14 (IsSubgradientAt)

-- Domain sampling:
-- * source-facing owner in this file: `SpaceDilationMethod`
-- * chapter owner reused here: `Point` together with the bridge `IsSubgradientAt`
-- * mathlib owner reused here: `Matrix.toEuclideanLin`
-- Primitive data remain the source iterate, vector subgradient, and dilation matrix. The
-- coordinate-level matrix action wrapper has been deleted in favor of the canonical Euclidean
-- matrix action.

/- Formulas (14.3.38)–(14.3.40) use the space-dilation primitives in ReasLib. -/
#check @_root_.SpaceDilationMethod.denominator
#check @_root_.SpaceDilationMethod.denominator_eq
#check @_root_.SpaceDilationMethod.direction
#check @_root_.SpaceDilationMethod.direction_eq
#check @_root_.SpaceDilationMethod.matrixUpdate
#check @_root_.SpaceDilationMethod.matrixUpdate_eq
#check @_root_.SpaceDilationMethod.stepSize
#check @_root_.SpaceDilationMethod.stepSize_pos
#check @_root_.SpaceDilationMethod.beta
#check @_root_.SpaceDilationMethod.beta_pos
#check @_root_.SpaceDilationMethod.beta_lt_one
#check @_root_.SpaceDilationMethod.scaleFactor
#check @_root_.SpaceDilationMethod.scaleFactor_pos

#check @_root_.spaceDilationRateFactor

#check @_root_.SpaceDilationMethod

namespace SpaceDilationMethod

#check @_root_.SpaceDilationMethod.objectiveValueAt

#check @_root_.SpaceDilationMethod.objectiveValueAt_eq

#check @_root_.SpaceDilationMethod.denominatorAt

#check @_root_.SpaceDilationMethod.directionAt

#check @_root_.SpaceDilationMethod.matrixUpdateAt

recall _root_.SpaceDilationMethod.denominatorAt_eq (method : SpaceDilationMethod n) (k : ℕ) :
    method.denominatorAt k =
      SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)

recall _root_.SpaceDilationMethod.directionAt_eq (method : SpaceDilationMethod n) (k : ℕ) :
    method.directionAt k =
      SpaceDilationMethod.direction (method.dilation k) (method.subgradient k)

recall _root_.SpaceDilationMethod.matrixUpdateAt_eq (method : SpaceDilationMethod n) (k : ℕ) :
    method.matrixUpdateAt k =
      SpaceDilationMethod.matrixUpdate
        (method.dilation k)
        (method.subgradient k)
        (SpaceDilationMethod.scaleFactor n)
        (SpaceDilationMethod.beta n)

recall _root_.SpaceDilationMethod.subgradient_mem_at (method : SpaceDilationMethod n) {k : ℕ} (hk : 1 ≤ k) :
    IsSubgradientAt method.objective (method.iterate k) (method.subgradient k)

#check @_root_.SpaceDilationMethod.one_lt_dimension

#check @_root_.SpaceDilationMethod.denominator_pos_at

recall _root_.SpaceDilationMethod.iterate_succ_eq_add_direction (method : SpaceDilationMethod n) {k : ℕ} (hk : 1 ≤ k) :
    method.iterate (k + 1) = method.iterate k + SpaceDilationMethod.stepSize n • method.directionAt k

#check @_root_.SpaceDilationMethod.dilation_succ_eq_matrixUpdateAt

end SpaceDilationMethod

#print axioms SpaceDilationMethod.denominator
#print axioms SpaceDilationMethod.direction
#print axioms SpaceDilationMethod.matrixUpdate
#print axioms SpaceDilationMethod.stepSize
#print axioms SpaceDilationMethod.beta
#print axioms SpaceDilationMethod.scaleFactor
#print axioms spaceDilationRateFactor
#print axioms subdifferentialAt

end
