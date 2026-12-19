/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_2_extra_1
import ReasLib.Optimization.Constraints.MixedPenalty.Power

open ReasLib.Optimization.Constraints (MixedConstraintProblem)

/- Section 10.2 writes `P_σ` for `problem.powerPenaltyObjective σ α`.
The positive-parameter bundled form is `MixedPenalty.power`, and `IsMinOn` expresses
global minimization on `Set.univ`. -/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Lemma_10_2_1.lean
Chapter10 Lemma 10.2.1 (1): if `0 < σ₁ < σ₂` and `x σ` globally minimizes `P_σ` for every
positive `σ`, with fixed exponent `α`, then `P_(σ₁)(x σ₁) ≤ P_(σ₂)(x σ₂)`. -/
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.powerPenaltyValue_le :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) {α : ℝ}
    (x : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.powerPenaltyObjective σ α) Set.univ (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
      problem.powerPenaltyObjective σ₁ α (x σ₁) ≤ problem.powerPenaltyObjective σ₂ α (x σ₂))

/- The powered violation term `‖c⁽-⁾(x σ)‖^α` is antitone along global minimizers
of the simple penalty subproblems. -/
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.violationRpow_le_of_powerPenalty_isMinOn :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) {α : ℝ}
    (x : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.powerPenaltyObjective σ α) Set.univ (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
      Real.rpow ‖MixedConstraintProblem.constraintViolation problem (x σ₂)‖ α ≤
        Real.rpow ‖MixedConstraintProblem.constraintViolation problem (x σ₁)‖ α)

/- Chapter10 Lemma 10.2.1 (2): under the same simple-penalty setup with fixed exponent `α`,
`problem.objective (x σ₁) ≤ problem.objective (x σ₂)` whenever `0 < σ₁ < σ₂`. -/
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.objective_le_of_powerPenalty_isMinOn :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) {α : ℝ}
    (x : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.powerPenaltyObjective σ α) Set.univ (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
      problem.objective (x σ₁) ≤ problem.objective (x σ₂))

/- Chapter10 Lemma 10.2.1 (3): under the same simple-penalty setup with fixed `α > 0`,
the source violation norm `‖c⁽-⁾(x σ)‖` is antitone in `σ` for `0 < σ₁ < σ₂`. -/
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.violationNorm_le_of_powerPenalty_isMinOn :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) {α : ℝ}
    (x : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.powerPenaltyObjective σ α) Set.univ (x σ)) →
    0 < α → ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
      ‖MixedConstraintProblem.constraintViolation problem (x σ₂)‖ ≤
        ‖MixedConstraintProblem.constraintViolation problem (x σ₁)‖)
