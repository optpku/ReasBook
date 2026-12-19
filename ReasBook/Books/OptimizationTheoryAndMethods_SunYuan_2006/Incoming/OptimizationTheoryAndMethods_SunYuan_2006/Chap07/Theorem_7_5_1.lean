/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_2
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import ReasLib.Optimization.Broyden.WeightedLeastChange

open Matrix

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_5_1.lean
Equation (7.5.11) is the symmetrized Broyden update with the Chapter 7 least-squares
secant vector `v`. It uniquely minimizes the weighted Frobenius change from `B`
among matrices with symmetric increment satisfying the secant equation.
-/
#check (_root_.Broyden.symmetrizedLimit_isUniqueWeightedMinimizer_of_posDef :
    ∀ {n : ℕ} (B T : Matrix (Fin n) (Fin n) ℝ) (s v y : EuclideanSpace ℝ (Fin n)),
      0 < dotProduct s v →
      T.PosDef →
      (T * Tᵀ).mulVec s = v →
      let Bbar := symmetrizedBroydenLimit B s y v
      let δ : Matrix (Fin n) (Fin n) ℝ → ℝ := weightedFrobeniusNorm T⁻¹
      let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
        {Bnext | (Bnext - B).IsSymm ∧ Bnext.mulVec s = y}
      Bbar ∈ feasibleSet ∧
        IsMinOn (fun Bnext ↦ δ (Bnext - B)) feasibleSet Bbar ∧
        ∀ Bnext ∈ feasibleSet, δ (Bnext - B) = δ (Bbar - B) → Bnext = Bbar)
