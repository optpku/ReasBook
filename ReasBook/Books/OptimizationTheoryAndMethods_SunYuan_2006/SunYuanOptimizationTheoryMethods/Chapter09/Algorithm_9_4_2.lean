/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Definition_9_1_extra_1
import ReasLib.Optimization.Algorithms.QuadraticActiveSet

open Matrix

noncomputable section

section Chapter09Algorithm942

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "EqMultiplier" => EuclideanSpace ℝ (Fin me)
local notation "IneqMultiplier" => EuclideanSpace ℝ (Fin mi)

-- This file reuses the Chapter 9 quadratic-program owner from
-- `Definition_9_1_extra_1` and adds the source-facing Algorithm 9.4.2 working-set API.

namespace QuadraticProgram

#check @_root_.QuadraticProgram.activeSet

#check @_root_.QuadraticProgram.mem_activeSet_iff

#check @_root_.QuadraticProgram.workingSetFeasibleDirections

#check @_root_.QuadraticProgram.workingSetSubproblemObjective

#check @_root_.QuadraticProgram.solvesWorkingSetSubproblem

#check @_root_.QuadraticProgram.solvesWorkingSetSubproblem_iff

#check @_root_.QuadraticProgram.isActiveSetStepSize

#check @_root_.QuadraticProgram.isActiveSetStepSize_iff

/-- The Step-2 leaving-index rule `(9.4.18)` chooses a working inequality whose multiplier is
negative and minimal among the current working inequalities. Since `workingSet` stores only the
inequality part of `S_k = E ∪ I(x_k)`, this is exactly the source minimization over
`S_k ∩ I`. -/
def IsStepTwoLeavingIndex
    (workingSet : Finset (Fin mi)) (ineqMultiplier : IneqMultiplier) (leaving : Fin mi) : Prop :=
  leaving ∈ workingSet ∧
    ineqMultiplier leaving < 0 ∧
    ∀ i : Fin mi, i ∈ workingSet → ineqMultiplier leaving ≤ ineqMultiplier i

/-- Unfolding `IsStepTwoLeavingIndex` gives the source `(9.4.18)` minimization rule on the
working inequality multipliers. -/
theorem isStepTwoLeavingIndex_iff
    (workingSet : Finset (Fin mi)) (ineqMultiplier : IneqMultiplier) (leaving : Fin mi) :
    IsStepTwoLeavingIndex workingSet ineqMultiplier leaving ↔
      leaving ∈ workingSet ∧
        ineqMultiplier leaving < 0 ∧
        ∀ i : Fin mi, i ∈ workingSet → ineqMultiplier leaving ≤ ineqMultiplier i :=
  Iff.rfl

#check @_root_.QuadraticProgram.ZeroDirectionDropState

namespace ZeroDirectionDropState

#check @_root_.QuadraticProgram.ZeroDirectionDropState.leaving_mem

#check @_root_.QuadraticProgram.ZeroDirectionDropState.multiplier_neg

end ZeroDirectionDropState

#check @_root_.QuadraticProgram.PartialStepConstraintEntry

#check @_root_.QuadraticProgram.ActiveSetMethod

/-- An active-set method can be evaluated as its iterate sequence `x`. -/
instance (P : QuadraticProgram n me mi) (x1 : Point) :
    CoeFun (ActiveSetMethod P x1) (fun _ ↦ ℕ → Point) where
  coe A := A.x

#check @_root_.QuadraticProgram.ActiveSetMethod.coe_apply

#check @_root_.QuadraticProgram.ActiveSetMethod.x1_mem_feasibleSet

#check @_root_.QuadraticProgram.ActiveSetMethod.terminatedAt

#check @_root_.QuadraticProgram.ActiveSetMethod.terminatedAt_iff

#check @_root_.QuadraticProgram.ActiveSetMethod.zeroDirectionStopsOrDrops

#check @_root_.QuadraticProgram.ActiveSetMethod.nonzeroDirectionSpec

end QuadraticProgram

end Chapter09Algorithm942
