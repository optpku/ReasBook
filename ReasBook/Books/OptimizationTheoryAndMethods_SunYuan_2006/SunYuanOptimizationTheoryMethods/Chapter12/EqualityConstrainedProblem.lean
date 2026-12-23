/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.Algorithm_12_1_1
import ReasLib.Optimization.EqualityConstrained.Problem
import Mathlib.Tactic.Recall

noncomputable section

open scoped BigOperators

section

variable {n m : ℕ}

local notation "Point" => LagrangeNewtonPoint n
local notation "Multiplier" => LagrangeNewtonMultiplier m
local notation "HessianMatrix" => Matrix (Fin n) (Fin n) ℝ
local notation "ConstraintMatrix" => Matrix (Fin n) (Fin m) ℝ
local notation "KKTIndex" => Sum (Fin n) (Fin m)
local notation "KKTMatrix" => Matrix KKTIndex KKTIndex ℝ

#check @_root_.EqualityConstrainedProblem

namespace EqualityConstrainedProblem

#check @_root_.EqualityConstrainedProblem.constraintVector

recall _root_.EqualityConstrainedProblem.constraintVector_apply (problem : EqualityConstrainedProblem n m) (x : LagrangeNewtonPoint n) (i : Fin m) :
    problem.constraintVector x i = problem.constraint i x

#check @_root_.EqualityConstrainedProblem.feasibleSet

/-- Equality-constrained feasibility is membership in `problem.feasibleSet`. -/
instance : Membership (LagrangeNewtonPoint n) (EqualityConstrainedProblem n m) where
  mem problem x := x ∈ problem.feasibleSet

recall _root_.EqualityConstrainedProblem.mem_feasibleSet_iff (problem : EqualityConstrainedProblem n m) (x : LagrangeNewtonPoint n) :
    x ∈ problem.feasibleSet ↔
      ∀ i : Fin m, problem.constraint i x = 0

/-- The fixed equality-constrained problem viewed as the Chapter 10 mixed-constraint owner with
only equality constraints. -/
def toStandardPenaltyProblem
    (problem : EqualityConstrainedProblem n m) : StandardPenaltyProblem n m where
  eqCount := m
  eqCount_le := le_rfl
  objective := problem.objective
  constraint := problem.constraint

/-- The Chapter 10 constraint map of `problem.toStandardPenaltyProblem` is exactly the canonical
constraint vector of the equality-constrained owner. -/
@[simp] theorem toStandardPenaltyProblem_constraintMap
    (problem : EqualityConstrainedProblem n m) (x : Point) :
    problem.toStandardPenaltyProblem.constraintMap x = problem.constraintVector x :=
  rfl

/-- Because `problem.toStandardPenaltyProblem` has only equality constraints, its Chapter 10
violation vector is exactly `problem.constraintVector x`. -/
@[simp] theorem toStandardPenaltyProblem_constraintViolation
    (problem : EqualityConstrainedProblem n m) (x : Point) :
    c⁽-⁾[problem.toStandardPenaltyProblem] x = problem.constraintVector x := by
  ext i
  simp [StandardPenaltyProblem.constraintViolation,
    EqualityConstrainedProblem.toStandardPenaltyProblem]

/-- Feasibility for the equality-constrained owner agrees with feasibility for its Chapter 10
equality-only bridge. -/
@[simp] theorem mem_toStandardPenaltyProblem_iff
    (problem : EqualityConstrainedProblem n m) (x : Point) :
    x ∈ problem.toStandardPenaltyProblem ↔ x ∈ problem := by
  constructor
  · intro hx
    have hEq :
        ∀ i : Fin m,
          problem.toStandardPenaltyProblem.constraint i x = 0 := by
      have hx' :=
        (StandardPenaltyProblem.mem_feasibleSet_iff problem.toStandardPenaltyProblem x).1 hx
      intro i
      exact hx'.1 i i.2
    exact (problem.mem_feasibleSet_iff x).2 fun i ↦ by
      simpa [EqualityConstrainedProblem.toStandardPenaltyProblem] using hEq i
  · intro hx
    refine (StandardPenaltyProblem.mem_feasibleSet_iff problem.toStandardPenaltyProblem x).2 ?_
    refine ⟨?_, ?_⟩
    · intro i hi
      simpa [EqualityConstrainedProblem.toStandardPenaltyProblem] using
        (problem.mem_feasibleSet_iff x).1 hx i
    · intro i hi
      exact (Nat.not_lt_of_ge hi i.2).elim

#check @_root_.EqualityConstrainedProblem.lagrangian

recall _root_.EqualityConstrainedProblem.lagrangian_eq (problem : EqualityConstrainedProblem n m) (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    problem.lagrangian x lam =
      problem.objective x - ∑ i : Fin m, lam i * problem.constraint i x

#check @_root_.EqualityConstrainedProblem.constraintLinearization

recall _root_.EqualityConstrainedProblem.constraintLinearization_eq (problem : EqualityConstrainedProblem n m) (x d : LagrangeNewtonPoint n) (i : Fin m) :
    problem.constraintLinearization x d i =
      problem.constraint i x +
        dotProduct d (@gradient ℝ Point _ _ _ _ (problem.constraint i) x)

#check @_root_.EqualityConstrainedProblem.constraintGradientCombination

recall _root_.EqualityConstrainedProblem.constraintGradientCombination_eq (problem : EqualityConstrainedProblem n m) (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    problem.constraintGradientCombination x lam =
      ∑ i : Fin m, lam i • (@gradient ℝ Point _ _ _ _ (problem.constraint i) x)

#check @_root_.EqualityConstrainedProblem.constraintGradientMatrix

recall _root_.EqualityConstrainedProblem.constraintGradientMatrix_apply (problem : EqualityConstrainedProblem n m) (x : LagrangeNewtonPoint n)
    (row : Fin n) (col : Fin m) :
    problem.constraintGradientMatrix x row col =
      (@gradient ℝ Point _ _ _ _ (problem.constraint col) x) row

#check @_root_.EqualityConstrainedProblem.lagrangeNewtonKKTMatrix

recall _root_.EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq (problem : EqualityConstrainedProblem n m) (x : LagrangeNewtonPoint n)
    (hessianApprox : Matrix (Fin n) (Fin n) ℝ) :
    problem.lagrangeNewtonKKTMatrix x hessianApprox =
      Matrix.fromBlocks
        hessianApprox
        (-problem.constraintGradientMatrix x)
        (-(problem.constraintGradientMatrix x).transpose)
        0

#check @_root_.EqualityConstrainedProblem.IsKKTPoint

recall _root_.EqualityConstrainedProblem.isKKTPoint_iff (problem : EqualityConstrainedProblem n m) (xStar : LagrangeNewtonPoint n)
    (lamStar : LagrangeNewtonMultiplier m) :
    EqualityConstrainedProblem.IsKKTPoint problem xStar lamStar ↔
      xStar ∈ problem ∧
        gradient (fun x : Point ↦ problem.lagrangian x lamStar) xStar = 0

end EqualityConstrainedProblem

end
