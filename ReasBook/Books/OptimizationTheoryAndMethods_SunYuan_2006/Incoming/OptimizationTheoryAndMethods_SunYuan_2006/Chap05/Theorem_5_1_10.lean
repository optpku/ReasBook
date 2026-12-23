/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_2
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import ReasLib.Optimization.Broyden.WeightedLeastChange

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_1_10.lean
The Hessian-form weighted least-change problem adds symmetry to the secant
constraint. For symmetric `B` and symmetric nonsingular `M` with `cᵀs > 0`
and `M c = M⁻¹ s`, the explicit symmetrized Broyden limit is feasible and
uniquely minimizes the weighted Frobenius change from `B`.
-/
#check (_root_.Broyden.symmetrizedLimit_isUniqueWeightedMinimizer :
    ∀ {n : ℕ}
    (B M : Matrix (Fin n) (Fin n) ℝ) (c s y : EuclideanSpace ℝ (Fin n))
    (_hB : B.IsSymm) (_hM : M.IsSymm) (_hMdet : IsUnit M.det)
    (_hcs : 0 < dotProduct c s) (_hMc : M.mulVec c.ofLp = (M⁻¹).mulVec s.ofLp),
    let Bbar := symmetrizedBroydenLimit B s y c
    let objective : Matrix (Fin n) (Fin n) ℝ → ℝ := fun Bhat ↦ weightedFrobeniusNorm M (Bhat - B)
    let feasibleSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {Bhat | Bhat.IsSymm ∧ satisfiesQuasiNewtonEquationHessianForm Bhat.toEuclideanLin s y}
    (Bbar.IsSymm ∧ satisfiesQuasiNewtonEquationHessianForm Bbar.toEuclideanLin s y) ∧
      IsMinOn objective feasibleSet Bbar ∧
      ∀ Bhat : Matrix (Fin n) (Fin n) ℝ, Bhat ∈ feasibleSet →
        IsMinOn objective feasibleSet Bhat → Bhat = Bbar)

#check _root_.Broyden.symmetrizedLimit_weightedFrobenius_le
#check _root_.Broyden.eq_symmetrizedLimit_of_weightedFrobenius_eq
#check _root_.Broyden.symmetrizedLimit_isMinOn_weightedFrobenius
