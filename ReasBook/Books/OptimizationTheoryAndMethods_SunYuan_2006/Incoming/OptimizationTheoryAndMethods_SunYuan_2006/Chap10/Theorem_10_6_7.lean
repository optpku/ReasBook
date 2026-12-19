/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_6_7
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section
variable {n m : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin m)

-- S-077-L50
recall _root_.isLocalMin_nonsmoothExactPenalty_of_isLagrangeMultiplier_of_licq (problem : StandardPenaltyProblem n m) (xStar : Point) (lamStar : ConstraintPoint)
    (σ : ℝ) (h : ConstraintPoint → ℝ) [IsStrongDistanceFunction h]
    (h_localMin : IsLocalMinOn problem.objective problem.feasibleSet xStar)
    (h_multiplier : problem.IsLagrangeMultiplier xStar lamStar)
    (h_objective_contDiff : ContDiffAt ℝ 1 problem.objective xStar)
    (h_constraint_contDiff : ∀ i, ContDiffAt ℝ 1 (problem.constraint i) xStar)
    (h_licq : problem.LicqAt xStar)
    (h_sigma :
      ∃ δ : ℝ, 0 < δ ∧ (∀ c : ConstraintPoint, δ * ‖c‖₁ ≤ h c) ∧
        σ * δ > ‖lamStar‖∞) :
    IsLocalMin (problem.nonsmoothExactPenalty h σ) xStar

end
end
