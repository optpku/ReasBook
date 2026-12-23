/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Algorithm_9_4_2
import Mathlib.Order.Bounds.Basic

open Matrix

noncomputable section

section Chapter09Theorem944Run

variable {n me mi : ℕ}

namespace QuadraticProgram

/-- The final source paragraph only allows an indefinite working-set stage to imply global
unboundedness when the chosen direction satisfies `(9.4.49)` or `(9.4.50)` and every inactive
inequality has nonnegative directional derivative; otherwise the algorithm takes the maximal
feasible step and continues. This predicate records that missing source-side Step-1
certificate. -/
def ActiveSetMethod.SourceUnboundedStageCertificate
    (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n))
    (workingSet : Finset (Fin mi)) : Prop :=
  ∃ d : EuclideanSpace ℝ (Fin n),
    d ∈ P.workingSetFeasibleDirections workingSet ∧
      (dotProduct d (P.G.mulVec d) < 0 ∨
        (dotProduct (P.G.mulVec x) d + dotProduct P.g d < 0 ∧
          dotProduct d (P.G.mulVec d) = 0)) ∧
      ∀ i : Fin mi, i ∉ workingSet → 0 ≤ (P.Aineq.mulVec d) i

/-- The source Step-1 unbounded branch of Algorithm 9.4.2 at stage `k`: the working-set
subproblem is unbounded below on its feasible-direction set, and the source proof's
`(9.4.49)`-`(9.4.50)` plus inactive-constraint condition certify that this already forces the
original quadratic program to be unbounded below. -/
def ActiveSetMethod.UnboundedStage
    (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n))
    (workingSet : Finset (Fin mi)) : Prop :=
  ¬ BddBelow
      ((P.workingSetSubproblemObjective x) '' P.workingSetFeasibleDirections workingSet) ∧
    ActiveSetMethod.SourceUnboundedStageCertificate P x workingSet

/-- The bounded-subproblem branch of Algorithm 9.4.2 records the current working-set subproblem
solution together with the source Step-1 feasible-direction condition and the Step-2 and Step-3
update rules. This is the source-faithful branch not already covered by
`ActiveSetMethod.UnboundedStage`. -/
def ActiveSetMethod.SolvedStage
    (P : QuadraticProgram n me mi)
    (x : EuclideanSpace ℝ (Fin n))
    (workingSet workingSetNext : Finset (Fin mi))
    (direction xNext : EuclideanSpace ℝ (Fin n))
    (stepSize : ℝ)
    (eqMultiplier : EuclideanSpace ℝ (Fin me))
    (ineqMultiplier : EuclideanSpace ℝ (Fin mi))
    (entering : Fin mi)
    (leaving : Fin mi) : Prop :=
  direction ∈ P.workingSetFeasibleDirections workingSet ∧
    P.solvesWorkingSetSubproblem x workingSet direction ∧
    (direction = 0 →
      P.G.mulVec x + P.g =
        P.Aeqᵀ *ᵥ eqMultiplier + P.Aineqᵀ *ᵥ ineqMultiplier) ∧
    (direction = 0 →
      ∀ i : Fin mi, i ∉ workingSet → ineqMultiplier i = 0) ∧
    (direction = 0 →
      (∀ i : Fin mi, i ∈ workingSet → 0 ≤ ineqMultiplier i) ∨
        ZeroDirectionDropState
          workingSet
          workingSetNext
          x
          xNext
          ineqMultiplier
          leaving) ∧
    (direction ≠ 0 → P.isActiveSetStepSize x direction stepSize) ∧
    (direction ≠ 0 → xNext = x + stepSize • direction) ∧
    (direction ≠ 0 → stepSize = 1 → workingSetNext = workingSet) ∧
    (direction ≠ 0 → stepSize < 1 →
      PartialStepConstraintEntry
        P
        workingSet
        workingSetNext
        xNext
        entering)

/-- Chapter09 Algorithm 9.4.2, encoded in the source-facing form needed by Theorem 9.4.4:
starting from the feasible point `x1`, each stage either solves the working-set subproblem and
follows the Step-2/Step-3 update rules, or else the working-set subproblem is unbounded below.
The field `active` records the genuine algorithm stages, `fullStep_returns_zeroDirection`
captures the source full-step selection rule used in Theorem 9.4.4, and `frozen_of_inactive`
encodes the harmless constant extension after the algorithm has already stopped. Later
proof-only consequences of these source stages are kept out of this public run owner and can be
packaged separately inside the theorem file when needed. -/
structure ActiveSetMethod.Run (P : QuadraticProgram n me mi)
    (x1 : EuclideanSpace ℝ (Fin n)) where
  active : ℕ → Prop
  x : ℕ → EuclideanSpace ℝ (Fin n)
  workingSet : ℕ → Finset (Fin mi)
  direction : ℕ → EuclideanSpace ℝ (Fin n)
  stepSize : ℕ → ℝ
  eqMultiplier : ℕ → EuclideanSpace ℝ (Fin me)
  ineqMultiplier : ℕ → EuclideanSpace ℝ (Fin mi)
  enteringIndex : ℕ → Fin mi
  leavingIndex : ℕ → Fin mi
  active_zero : active 0
  x_initial : x 0 = x1
  workingSet_initial : workingSet 0 = P.activeSet x1
  feasible : ∀ k : ℕ, x k ∈ P.feasibleSet
  stage :
    ∀ k : ℕ, active k →
      ActiveSetMethod.SolvedStage
          P
          (x k)
          (workingSet k)
          (workingSet (k + 1))
          (direction k)
          (x (k + 1))
          (stepSize k)
          (eqMultiplier k)
          (ineqMultiplier k)
          (enteringIndex k)
          (leavingIndex k) ∨
        ActiveSetMethod.UnboundedStage P (x k) (workingSet k)
  fullStep_returns_zeroDirection :
    ∀ k : ℕ, active k →
      ActiveSetMethod.SolvedStage
          P
          (x k)
          (workingSet k)
          (workingSet (k + 1))
          (direction k)
          (x (k + 1))
          (stepSize k)
          (eqMultiplier k)
          (ineqMultiplier k)
          (enteringIndex k)
          (leavingIndex k) →
        direction k ≠ 0 →
        stepSize k = 1 →
        direction (k + 1) = 0
  active_succ_iff :
    ∀ k : ℕ,
      active (k + 1) ↔
        active k ∧
          ¬ (direction k = 0 ∧
              ∀ i : Fin mi, i ∈ workingSet k → 0 ≤ ineqMultiplier k i) ∧
          ¬ ActiveSetMethod.UnboundedStage P (x k) (workingSet k)
  frozen_of_inactive :
    ∀ k : ℕ, ¬ active k →
      x (k + 1) = x k ∧
        workingSet (k + 1) = workingSet k ∧
        direction k = 0

/-- The source initial iterate `x₁` is feasible because every stage of
`ActiveSetMethod.Run` records feasible iterates, `active 0`, and `x 0 = x₁`. -/
theorem ActiveSetMethod.Run.x1_mem_feasibleSet
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) :
    x1 ∈ P.feasibleSet := by
  simpa [A.x_initial] using A.feasible 0

/-- Every solved-stage witness in the item-owned run owner carries the source Step-1 feasible
direction condition for the chosen working-set search direction. -/
theorem ActiveSetMethod.SolvedStage.direction_mem_workingSetFeasibleDirections
    {P : QuadraticProgram n me mi}
    {x direction xNext : EuclideanSpace ℝ (Fin n)}
    {workingSet workingSetNext : Finset (Fin mi)}
    {stepSize : ℝ}
    {eqMultiplier : EuclideanSpace ℝ (Fin me)}
    {ineqMultiplier : EuclideanSpace ℝ (Fin mi)}
    {entering leaving : Fin mi}
    (hstage :
      ActiveSetMethod.SolvedStage
        P
        x
        workingSet
        workingSetNext
        direction
        xNext
        stepSize
        eqMultiplier
        ineqMultiplier
        entering
        leaving) :
    direction ∈ P.workingSetFeasibleDirections workingSet :=
  hstage.1

/-- The algorithm terminates at stage `k` exactly when `k` is a genuine algorithm stage, the
current direction is zero, and the working-set inequality multipliers are all nonnegative. -/
def ActiveSetMethod.Run.terminatedAt
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k : ℕ) : Prop :=
  A.active k ∧
    A.direction k = 0 ∧
      ∀ i : Fin mi, i ∈ A.workingSet k → 0 ≤ A.ineqMultiplier k i

/-- Unfolding `ActiveSetMethod.Run.terminatedAt` gives the zero-direction and
nonnegative-multiplier stopping test from Algorithm 9.4.2 on a genuine algorithm stage. -/
theorem ActiveSetMethod.Run.terminatedAt_iff
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k : ℕ) :
    A.terminatedAt k ↔
      A.active k ∧
        A.direction k = 0 ∧
          ∀ i : Fin mi, i ∈ A.workingSet k → 0 ≤ A.ineqMultiplier k i :=
  Iff.rfl

end QuadraticProgram

end Chapter09Theorem944Run
