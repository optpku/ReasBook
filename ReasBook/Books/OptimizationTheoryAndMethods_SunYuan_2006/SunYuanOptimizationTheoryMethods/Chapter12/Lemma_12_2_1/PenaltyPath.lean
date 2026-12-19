/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1
import Mathlib.Data.Real.Basic

noncomputable section

section

variable {n m : ℕ}

namespace StandardPenaltyProblem

/-- The Chapter 12 `L₁` exact penalty attached to `problem` is the exact penalty
`x ↦ problem.objective x + σ * ‖c⁽-⁾[problem] x‖₁`. -/
def l1ExactPenalty
    (problem : StandardPenaltyProblem n m) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  problem.nonsmoothExactPenalty (fun c ↦ ‖c‖₁) σ

/-- Evaluating `problem.l1ExactPenalty σ` gives the source formula
`f(x) + σ * ‖c⁽-⁾[problem] x‖₁`. -/
@[simp] theorem l1ExactPenalty_apply
    (problem : StandardPenaltyProblem n m) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    problem.l1ExactPenalty σ x =
      problem.objective x + σ * ‖c⁽-⁾[problem] x‖₁ :=
  rfl

end StandardPenaltyProblem

/-- Thin scalar-path bridge from the Chapter 12 exact-penalty owner to scalar derivative APIs. -/
abbrev sqpPenaltyPath
    (problem : StandardPenaltyProblem n m)
    (xk dk : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (α : ℝ) : ℝ :=
  problem.l1ExactPenalty σ (xk + α • dk)

/-- Evaluating `sqpPenaltyPath problem xk dk σ α` gives `P(xk + α • dk, σ)`. -/
@[simp] theorem sqpPenaltyPath_apply
    (problem : StandardPenaltyProblem n m)
    (xk dk : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (α : ℝ) :
    sqpPenaltyPath problem xk dk σ α =
      problem.l1ExactPenalty σ (xk + α • dk) :=
  rfl

end
