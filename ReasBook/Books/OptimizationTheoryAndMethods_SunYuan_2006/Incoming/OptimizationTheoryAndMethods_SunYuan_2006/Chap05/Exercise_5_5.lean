/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import ReasLib.Optimization.BFGS.WeightedLeastChange

open Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Exercise_5_5.lean
The inverse-Hessian BFGS update in formula (5.1.49) is the unique solution of the
dual least-change problem (5.1.79). The canonical update has the same compact form
by `BFGS.inverseUpdate_eq_compactForm`. -/
#check (_root_.BFGS.inverseUpdate_isUniqueWeightedMinimizer :
    ∀ {n : ℕ}
    (H M : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (_hH : H.IsSymm) (_hM : M.IsSymm) (_hMdet : IsUnit M.det)
    (_hsy : 0 < dotProduct s y) (_hMs : M.mulVec s.ofLp = (M⁻¹).mulVec y.ofLp),
    let Hbar := BFGS.inverseUpdate H y s
    let objective : Matrix (Fin n) (Fin n) ℝ → ℝ := fun Hhat ↦ weightedFrobeniusNorm M (Hhat - H)
    let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {Hhat | Hhat.IsSymm ∧ satisfiesQuasiNewtonEquation Hhat.toEuclideanLin y s}
    (Hbar.IsSymm ∧ satisfiesQuasiNewtonEquation Hbar.toEuclideanLin y s) ∧
      IsMinOn objective feasibleSet Hbar ∧
      ∀ Hhat : Matrix (Fin n) (Fin n) ℝ, Hhat ∈ feasibleSet →
        IsMinOn objective feasibleSet Hhat → Hhat = Hbar)

/- The minimization statement of the dual least-change problem. -/
#check (_root_.BFGS.inverseUpdate_isMinOn_weightedFrobenius :
    ∀ {n : ℕ}
    (H M : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (_hH : H.IsSymm) (_hM : M.IsSymm) (_hMdet : IsUnit M.det)
    (_hsy : 0 < dotProduct s y) (_hMs : M.mulVec s.ofLp = (M⁻¹).mulVec y.ofLp),
    let Hbar := BFGS.inverseUpdate H y s
    let objective : Matrix (Fin n) (Fin n) ℝ → ℝ := fun Hhat ↦ weightedFrobeniusNorm M (Hhat - H)
    let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {Hhat | Hhat.IsSymm ∧ satisfiesQuasiNewtonEquation Hhat.toEuclideanLin y s}
    IsMinOn objective feasibleSet Hbar)
