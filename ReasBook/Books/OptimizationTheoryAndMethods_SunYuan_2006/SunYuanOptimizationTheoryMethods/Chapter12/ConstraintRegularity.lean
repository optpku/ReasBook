/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem

noncomputable section

section

variable {n m : ℕ}

/-- Reusable neighborhood-`C³` regularity hypothesis for the equality-constraint map of an
`EqualityConstrainedProblem`. -/
abbrev constraintVectorContDiffOnNhds
    (problem : EqualityConstrainedProblem n m)
    (xStar : LagrangeNewtonPoint n) : Prop :=
  ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s

end
