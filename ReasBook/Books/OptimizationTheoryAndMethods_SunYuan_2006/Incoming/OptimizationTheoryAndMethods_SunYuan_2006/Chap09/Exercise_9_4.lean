/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.ScalarQuadratic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

noncomputable section

-- Semantic recall: `lean_leansearch` surfaced only generic matrix positive-definiteness API.
-- For this one-constraint exercise, the clean source-faithful surface is the explicit scalar dual
-- problem `max -(1 / 2) * (λ - 1)^2` over `λ ≥ 0`.

namespace SunYuan.Exercise94

/-- The explicit dual feasible set for Exercise 9.4 is the half-line `λ ≥ 0`. -/
def dualFeasibleSet : Set ℝ :=
  Set.Ici 0

/-- Unfolding `dualFeasibleSet` gives the half-line `λ ≥ 0`. -/
@[simp] theorem dualFeasibleSet_eq :
    dualFeasibleSet = Set.Ici 0 :=
  rfl

/-- Membership in `dualFeasibleSet` is exactly the scalar inequality
`0 ≤ λ`. -/
@[simp] theorem mem_dualFeasibleSet (l : ℝ) :
    l ∈ dualFeasibleSet ↔ 0 ≤ l :=
  Iff.rfl

/-- The explicit dual objective for Exercise 9.4 is `φ(λ) = -(1 / 2) * (λ - 1)^2`. -/
def dualObjective (l : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * (l - 1) ^ (2 : ℕ))

/-- Unfolding `dualObjective` gives the scalar quadratic formula
`φ(λ) = -(1 / 2) * (λ - 1)^2`. -/
@[simp] theorem dualObjective_eq (l : ℝ) :
    dualObjective l = -((1 / 2 : ℝ) * (l - 1) ^ (2 : ℕ)) :=
  rfl

/-- The scalar dual objective of Exercise 9.4 is always nonpositive. -/
theorem dualObjective_nonpos (l : ℝ) :
    dualObjective l ≤ 0 := by
  rw [dualObjective_eq]
  exact neg_nonpos.mpr <| mul_nonneg (by norm_num) (sq_nonneg (l - 1))

/-- The optimal dual multiplier for Exercise 9.4 is `λ = 1`. -/
def dualOptimizer : ℝ :=
  1

/-- Unfolding `dualOptimizer` gives the source multiplier `λ = 1`. -/
@[simp] theorem dualOptimizer_eq :
    dualOptimizer = 1 :=
  rfl

/-- The optimal multiplier `dualOptimizer` is feasible for the dual problem. -/
@[simp] theorem dualOptimizer_mem :
    dualOptimizer ∈ dualFeasibleSet := by
  simp [dualOptimizer]

/-- The dual objective vanishes at the optimizer `dualOptimizer = 1`. -/
@[simp] theorem dualObjective_optimizer :
    dualObjective dualOptimizer = 0 := by
  simp [dualObjective, dualOptimizer]

/-- Every multiplier has dual value at most the value at the optimizer
`dualOptimizer`. -/
theorem dualObjective_le_optimizer (l : ℝ) :
    dualObjective l ≤
      dualObjective dualOptimizer := by
  simpa [dualObjective_optimizer] using
    dualObjective_nonpos l

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Exercise_9_4.lean -/
/-- Chapter09 Exercise 9.4 (1): the explicit dual problem
`max dualObjective λ` subject to `λ ∈ dualFeasibleSet`
is solved by `dualOptimizer = 1`. -/
theorem dualIsMaxOn :
    IsMaxOn
      dualObjective
      dualFeasibleSet
      dualOptimizer := by
  exact ReasLib.isMaxOn_neg_mul_sub_sq dualFeasibleSet 1 (c := 1 / 2) (by norm_num)

/-- Chapter09 Exercise 9.4 (2): the optimal value of the dual problem is `0`. -/
theorem dualOptimalValue :
    dualObjective dualOptimizer = 0 :=
  dualObjective_optimizer

end SunYuan.Exercise94
