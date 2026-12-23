/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_1_extra_1
import ReasLib.Optimization.Algorithms.AugmentedLagrangian
import ReasLib.Optimization.Optimality.ApproximateMinimizer
import Mathlib.Tactic.Recall

open scoped BigOperators

noncomputable section

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin m)

namespace StandardPenaltyProblem

/-- The source augmented Lagrangian `(10.4.5)` used in the method below: equality-block
coordinates contribute `-(λ i) * cᵢ(x) + (1 / 2) * σ i * cᵢ(x)^2`, while inequality-block
coordinates use the same quadratic term when `cᵢ(x) < λ i / σ i` and the constant branch
`-((1 / 2 : ℝ) * (λ i)^2 / σ i)` otherwise. -/
def augmentedLagrangian
    (problem : StandardPenaltyProblem n m) (lam σ : ConstraintPoint) (x : Point) : ℝ :=
  problem.objective x +
    ∑ i : Fin m,
      if i.1 < problem.eqCount then
        (-(lam i) * problem.constraint i x +
          (1 / 2 : ℝ) * σ i * (problem.constraint i x) ^ (2 : ℕ))
      else if problem.constraint i x < lam i / σ i then
        (-(lam i) * problem.constraint i x +
          (1 / 2 : ℝ) * σ i * (problem.constraint i x) ^ (2 : ℕ))
      else
        (-((1 / 2 : ℝ) * (lam i) ^ (2 : ℕ) / σ i))

/-- Evaluating `problem.augmentedLagrangian lam σ x` expands to the source objective and the
coordinatewise penalty sum from `(10.4.5)`. -/
theorem augmentedLagrangian_eq
    (problem : StandardPenaltyProblem n m) (lam σ : ConstraintPoint) (x : Point) :
    problem.augmentedLagrangian lam σ x =
      problem.objective x +
        ∑ i : Fin m,
          if i.1 < problem.eqCount then
            (-(lam i) * problem.constraint i x +
              (1 / 2 : ℝ) * σ i * (problem.constraint i x) ^ (2 : ℕ))
          else if problem.constraint i x < lam i / σ i then
            (-(lam i) * problem.constraint i x +
              (1 / 2 : ℝ) * σ i * (problem.constraint i x) ^ (2 : ℕ))
          else
            (-((1 / 2 : ℝ) * (lam i) ^ (2 : ℕ) / σ i)) :=
  rfl

/-- The source multiplier update `(10.4.7)`-`(10.4.8)` used in the method below: equality
coordinates are `λ i - σ i * cᵢ(x)`, while inequality coordinates are
`max (λ i - σ i * cᵢ(x)) 0`. -/
def multiplierUpdate
    (problem : StandardPenaltyProblem n m) (lam σ : ConstraintPoint) (x : Point) :
    ConstraintPoint :=
  WithLp.toLp 2 fun i ↦
    if i.1 < problem.eqCount then
      lam i - σ i * problem.constraint i x
    else
      max (lam i - σ i * problem.constraint i x) 0

/-- The Step 3 acceptance test `(10.4.11)` compares the coordinatewise violation at `x_(k+1)`
against one quarter of the coordinatewise violation at `x_k`. -/
def penaltyUpdateTest
    (problem : StandardPenaltyProblem n m) (xk xNext : Point) (i : Fin m) : Bool :=
  decide
    (|(c⁽-⁾[problem] xNext) i| ≤
      (1 / 4 : ℝ) * |(c⁽-⁾[problem] xk) i|)

/-- Unfolding `problem.penaltyUpdateTest xk xNext i = true` gives the source Step 3 inequality
`|c⁽-⁾ᵢ(xNext)| ≤ (1 / 4) * |c⁽-⁾ᵢ(xk)|`. -/
theorem penaltyUpdateTest_eq_true_iff
    (problem : StandardPenaltyProblem n m) (xk xNext : Point) (i : Fin m) :
    problem.penaltyUpdateTest xk xNext i = true ↔
      |(c⁽-⁾[problem] xNext) i| ≤ (1 / 4 : ℝ) * |(c⁽-⁾[problem] xk) i| := by
  simp [penaltyUpdateTest]

/-- The source `ℓ∞`-norm of the violation vector `c⁽-⁾(x)`. -/
def linftyConstraintViolation (problem : StandardPenaltyProblem n m) (x : Point) : ℝ :=
  ‖WithLp.toLp (⊤ : ENNReal) (c⁽-⁾[problem] x).ofLp‖

/-- Evaluating `problem.linftyConstraintViolation x` expands to the `ℓ∞`-norm of
`c⁽-⁾[problem] x`. -/
theorem linftyConstraintViolation_eq (problem : StandardPenaltyProblem n m) (x : Point) :
    problem.linftyConstraintViolation x =
      ‖WithLp.toLp (⊤ : ENNReal) (c⁽-⁾[problem] x).ofLp‖ :=
  rfl

end StandardPenaltyProblem

-- Semantic recall: Chapter 10 already owns `StandardPenaltyProblem` in
-- `Definition_10_1_extra_1`, while the local Chapter 10 penalty files use `WithLp.toLp
-- (⊤ : ENNReal)` to express `ℓ∞` norms on `ℝ^m`. This item therefore records the algorithm data
-- directly over that chapter owner.

#check @_root_.Function.IsApproximateMinimizer

#check @_root_.Function.isApproximateMinimizer_iff

#check @_root_.AugmentedLagrangianMethod

namespace AugmentedLagrangianMethod

/-- An augmented Lagrangian method canonically coerces to its underlying constrained problem. -/
instance : Coe (AugmentedLagrangianMethod n m) (StandardPenaltyProblem n m) where
  coe method := method.problem

#check @_root_.AugmentedLagrangianMethod.initialPenaltyParameterPos

#check @_root_.AugmentedLagrangianMethod.stageObjective

recall _root_.AugmentedLagrangianMethod.stageObjective_apply (method : AugmentedLagrangianMethod n m) (k : ℕ) (x : Point) :
    method.stageObjective k x =
      method.problem.augmentedLagrangian
        (method.multiplier k)
        (method.penaltyParameter k)
        x

#check @_root_.AugmentedLagrangianMethod.penaltyUpdateTestAt

#check @_root_.AugmentedLagrangianMethod.penaltyUpdateConditionAt

#check @_root_.AugmentedLagrangianMethod.terminatedAt

recall _root_.AugmentedLagrangianMethod.terminatedAt_iff (method : AugmentedLagrangianMethod n m) (k : ℕ) :
    terminatedAt method k ↔
      method.problem.linftyConstraintViolation (method.iterate (k + 1)) ≤ method.tolerance

#check @_root_.AugmentedLagrangianMethod.penaltyUpdateTestAt_eq_true_iff

#check @_root_.AugmentedLagrangianMethod.approximateMinimizer_at_nextIterate

#check @_root_.AugmentedLagrangianMethod.penaltyParameter_update_eq

recall _root_.AugmentedLagrangianMethod.multiplier_update_eq (method : AugmentedLagrangianMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hstop : ¬ terminatedAt method k) :
    method.multiplier (k + 1) =
      method.problem.multiplierUpdate
        (method.multiplier k)
        (method.penaltyParameter k)
        (method.iterate (k + 1))

end AugmentedLagrangianMethod

#print axioms StandardPenaltyProblem.constraintViolation
#print axioms StandardPenaltyProblem.augmentedLagrangian
#print axioms StandardPenaltyProblem.multiplierUpdate
#print axioms StandardPenaltyProblem.linftyConstraintViolation
