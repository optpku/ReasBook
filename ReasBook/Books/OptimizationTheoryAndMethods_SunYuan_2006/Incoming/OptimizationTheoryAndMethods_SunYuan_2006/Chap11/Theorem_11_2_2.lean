/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped BigOperators Matrix.Norms.Frobenius
section Chapter11Theorem1122
variable {basicDim nonbasicDim : ℕ}
local notation "BasicPoint" => EuclideanSpace ℝ (Fin basicDim)
local notation "NonbasicPoint" => EuclideanSpace ℝ (Fin nonbasicDim)
local notation "Point" => BasicPoint × NonbasicPoint
namespace VariableEliminationMethod
local notation "Method" => @_root_.VariableEliminationMethod basicDim nonbasicDim

-- S-081-L122
recall _root_.VariableEliminationMethod.liminf_stationarityResidualNorm_eq_zero_or_objective_tendsto_atBot (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hReducedObjectiveC2 : ContDiffOn ℝ 2 method.reducedObjective Set.univ)
    (hReducedObjectiveHessianBound :
      ∃ M ∈ Set.Ioi (0 : ℝ),
        ∀ z : NonbasicPoint, ‖fderiv ℝ (gradient method.reducedObjective) z‖ ≤ M)
    (hRun : method.InfiniteGeneratedRun)
    (hCosine : method.reducedDirectionCosineSqPartialSumsDiverge) :
    liminf (fun k : ℕ ↦ ‖method.sourceStationarityResidualAt k‖) atTop = 0 ∨
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot

#check @VariableEliminationMethod.liminf_stationarityResidualNorm_eq_zero_of_bounded_reduced_iterates

#check @VariableEliminationMethod.counterexample_to_unqualified_dichotomy

#check @VariableEliminationMethod.counterexample_steepest_descent

end VariableEliminationMethod
end Chapter11Theorem1122
end
