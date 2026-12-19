/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_2_extra_1
import ReasLib.Optimization.Constraints.MixedPenalty.Iteration
import Mathlib.Tactic.Recall

noncomputable section

section

local notation:max "P_[" problem ", " α "](" σ ")" =>
  StandardPenaltyProblem.simplePenaltyObjective problem σ α

-- Domain sampling:
-- * primary domain: Chapter 10 simple-penalty methods for mixed equality/inequality constrained
--   problems in `ℝ^n`
-- * inspected project declarations of the same kind:
--   `StandardPenaltyProblem` and `c⁽-⁾[problem]` in `Definition_10_1_extra_1`,
--   `PenaltyFunction` in the same file as the canonical penalty-layer owner,
--   `StandardPenaltyProblem.simplePenaltyObjective` and `PenaltyFunction.simple` in
--   `Definition_10_2_extra_1`
-- * best owner abstraction: the source-facing stage objective belongs to
--   `StandardPenaltyProblem`; `PenaltyFunction.simple` is only the bundled bridge/view
-- * primitive data vs. derived API:
--   primitive data are the constrained problem, exponent, tolerance, the reached-stage
--   predicate, iterates, penalty parameters, and recorded reached-stage solves;
--   the stage penalty function, stopping predicate, and minimizer/update views are derived API

#check @_root_.SimplePenaltyFunctionMethod

namespace SimplePenaltyFunctionMethod

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- The mixed constrained problem supplied to the penalty iteration. -/
abbrev problem (method : SimplePenaltyFunctionMethod n m) : StandardPenaltyProblem n m :=
  method.toMixedConstraintProblem

/-- A simple penalty function method coerces to its underlying constrained problem. -/
instance : Coe (SimplePenaltyFunctionMethod n m) (StandardPenaltyProblem n m) where
  coe := SimplePenaltyFunctionMethod.problem

section

variable (method : SimplePenaltyFunctionMethod n m)

local notation:max "P_" σ => method.problem.simplePenaltyObjective σ method.penaltyExponent

recall _root_.SimplePenaltyFunctionMethod.subproblemSolution_isMinimizer {k : ℕ} (hk : 1 ≤ k) (hreached : method.reached k) :
    IsMinOn
      (P_ (method.penaltyParameter k))
      Set.univ
      (method.subproblemSolution k)

/-- The same minimizer certificate can be read through the canonical bundled owner
`PenaltyFunction.simple`. -/
theorem subproblemSolution_isMinimizer_simple
    {k : ℕ} (hk : 1 ≤ k) (hreached : method.reached k) :
    IsMinOn
      (PenaltyFunction.simple
        method.problem
        method.penaltyExponent
        method.penaltyExponentPos
        (method.penaltyParameter k)
        (method.penaltyParameterPos k hk hreached))
      Set.univ
      (method.subproblemSolution k) := by
  convert method.subproblemSolution_isMinimizer hk hreached using 1
  ext x
  exact
    (PenaltyFunction.simple_apply
      method.problem
      method.penaltyExponent
      method.penaltyExponentPos
      (method.penaltyParameter k)
      (method.penaltyParameterPos k hk hreached)
      x).symm

end

#check @_root_.SimplePenaltyFunctionMethod.terminatedAt

recall _root_.SimplePenaltyFunctionMethod.terminatedAt_iff (method : SimplePenaltyFunctionMethod n m) (k : ℕ) :
    method.terminatedAt k ↔
      ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖ ≤ method.tolerance

#check @_root_.SimplePenaltyFunctionMethod.reached_succ_iff_not_terminatedAt

#check @_root_.SimplePenaltyFunctionMethod.reached_of_reached_succ

/-- Helper for Chapter10 Algorithm 10.2.3: once a stage is not reached, the next stage cannot
be reached either. -/
theorem notReachedSuccOfNotReached
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hnotReached : ¬ method.reached k) :
    ¬ method.reached (k + 1) := by
  intro hreachedSucc
  -- Reachability is predecessor-closed, so a reached successor would force stage `k` to exist.
  exact hnotReached (method.reached_of_reached_succ hk hreachedSucc)

/-- Helper for Chapter10 Algorithm 10.2.3: termination at stage `k` rules out immediate
reachability of the next stage. -/
theorem notReachedNextOfTerminatedAt
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hterm : method.terminatedAt k) :
    ¬ method.reached (k + 1) := by
  intro hreachedSucc
  -- The successor-stage criterion turns a hypothetical next stage into `¬ terminatedAt k`.
  exact ((method.reached_succ_iff_not_terminatedAt hk).1 hreachedSucc).2 hterm

/-- Helper for Chapter10 Algorithm 10.2.3: if stage `k` terminates, then every later successor
gap `k + (t + 1)` is unreachable. -/
theorem notReachedGapOfTerminatedAt
    (method : SimplePenaltyFunctionMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hterm : method.terminatedAt k) :
    ∀ t : ℕ, ¬ method.reached (k + (t + 1)) := by
  intro t
  induction t with
  | zero =>
      -- The first later stage is excluded directly by termination at stage `k`.
      simpa using method.notReachedNextOfTerminatedAt hk hterm
  | succ t ih =>
      have hstage : 1 ≤ k + (t + 1) := by
        -- Any index of the form `k + (t + 1)` is a valid predecessor stage for the reachability
        -- recursion.
        simpa [Nat.add_assoc] using Nat.succ_le_succ (Nat.zero_le (k + t))
      -- After one unreachable stage appears, predecessor-closure prevents the next stage too.
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (method.notReachedSuccOfNotReached hstage ih)

#check @_root_.SimplePenaltyFunctionMethod.not_reached_of_terminatedAt

#check @_root_.SimplePenaltyFunctionMethod.iterate_update_eq

#check @_root_.SimplePenaltyFunctionMethod.penaltyParameter_update_eq

end SimplePenaltyFunctionMethod

end
