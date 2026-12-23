/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7
import SunYuanOptimizationTheoryMethods.Chapter08.Corollary_8_2_9

noncomputable section

section Chapter08Exercise83

variable {n m : ℕ} {E I : Set (Fin m)}

local notation "Point" => Fin n → ℝ

namespace ConstrainedOptimizationProblem

/-- Exercise 8.3 only needs neighborhood feasibility of the inactive
inequalities. Continuity there suffices, even for a nondifferentiable constraint. -/
theorem constraintQualificationAt_of_activeConstraints_linear_of_inactive
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (hxStar : xStar ∈ problem)
    (hi : problem.InactiveFeasibleNear xStar)
    (h_linear : ∀ i ∈ problem.activeConstraintIndexSet xStar,
      ∃ ci : Point →ₗ[ℝ] ℝ, problem.constraint i = ci) :
    problem.ConstraintQualificationAt xStar :=
  problem.constraintQualificationAt_of_lfcqAt_of_inactive xStar hxStar hi
    ((problem.lfcqAt_iff xStar).2 h_linear)

/-- Chapter08 Exercise 8.3: if every active constraint `cᵢ` of `problem` at the feasible point
`xStar` is linear, then the Chapter 8 constraint qualification `(8.2.19)` holds at `xStar`. This
is the source-facing bridge to the canonical owner `problem.LfcqAt xStar`. -/
theorem constraintQualificationAt_of_activeConstraints_linear
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (hxStar : xStar ∈ problem)
    (h_constraints : problem.HasConstraintGradientsAt xStar)
    (h_linear :
      ∀ i ∈ problem.activeConstraintIndexSet xStar,
        ∃ ci : Point →ₗ[ℝ] ℝ, problem.constraint i = ci) :
    problem.ConstraintQualificationAt xStar := by
  have h_lfcq : problem.LfcqAt xStar := (problem.lfcqAt_iff xStar).2 h_linear
  exact problem.constraintQualificationAt_of_lfcqAt xStar hxStar h_constraints h_lfcq

end ConstrainedOptimizationProblem

end Chapter08Exercise83
