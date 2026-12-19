/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_1_extra_1
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Pi
import ReasLib.Optimization.Problems.StandardConstraintProblem

-- Source/core/bridge triage for this file:
-- * source-facing: `StandardConstrainedOptimizationProblem` with the source contiguous
--   equality/inequality split.
-- * core/canonical: Chapter 1 `ConstrainedOptimizationProblem`.
-- * bridge/view: `eqIndices`, `ineqIndices`, `toConstrainedOptimizationProblem`, and the
--   derived classification predicates. The source nonlinearity clause is modeled as a predicate
--   on the standard owner rather than as primitive data, so affine/linear and quadratic
--   subclasses remain instances of the same ambient notion.

section

variable {n m : ℕ}

#check @_root_.StandardConstrainedOptimizationProblem

namespace StandardConstrainedOptimizationProblem

local notation "Point" => Fin n → ℝ
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

#check @_root_.StandardConstrainedOptimizationProblem.eqIndices

#check @_root_.StandardConstrainedOptimizationProblem.ineqIndices

#check @_root_.StandardConstrainedOptimizationProblem.mem_eqIndices_iff

#check @_root_.StandardConstrainedOptimizationProblem.mem_ineqIndices_iff

#check @_root_.StandardConstrainedOptimizationProblem.eqIndices_union_ineqIndices

#check @_root_.StandardConstrainedOptimizationProblem.eqIndices_disjoint_ineqIndices

/-- Forgetting the contiguous split data produces the generic Chapter 1 constrained optimization
problem with equality index set `eqIndices` and inequality index set `ineqIndices`. -/
def toConstrainedOptimizationProblem (P : StandardConstrainedOptimizationProblem n m) :
    ConstrainedOptimizationProblem n m P.eqIndices P.ineqIndices where
  objective := P.objective
  constraint := P.constraint
  eqIndices_union_ineqIndices := P.eqIndices_union_ineqIndices
  eqIndices_disjoint_ineqIndices := P.eqIndices_disjoint_ineqIndices

#check @_root_.StandardConstrainedOptimizationProblem.feasibleSet

/-- Feasibility in a standard constrained optimization problem is membership in its feasible set. -/
instance : Membership Point (StandardConstrainedOptimizationProblem n m) where
  mem P x := x ∈ P.feasibleSet

#check @_root_.StandardConstrainedOptimizationProblem.mem_feasibleSet_iff

/-- Forgetting to the generic constrained problem does not change the feasible set. -/
theorem toConstrainedOptimizationProblem_feasibleSet
    (P : StandardConstrainedOptimizationProblem n m) :
    P.toConstrainedOptimizationProblem.feasibleSet = P.feasibleSet :=
  rfl

#check @_root_.StandardConstrainedOptimizationProblem.IsUnconstrained

#check @_root_.StandardConstrainedOptimizationProblem.isUnconstrained_iff

#check @_root_.StandardConstrainedOptimizationProblem.HasAffineObjective

#check @_root_.StandardConstrainedOptimizationProblem.hasAffineObjective_iff

#check @_root_.StandardConstrainedOptimizationProblem.IsEqualityConstrained

/-- The predicate `IsEqualityConstrained` is proof-irrelevant. -/
instance isEqualityConstrained_subsingleton (P : StandardConstrainedOptimizationProblem n m) :
    Subsingleton P.IsEqualityConstrained := inferInstance

#check @_root_.StandardConstrainedOptimizationProblem.isEqualityConstrained_iff

#check @_root_.StandardConstrainedOptimizationProblem.IsLinearlyConstrained

#check @_root_.StandardConstrainedOptimizationProblem.isLinearlyConstrained_iff

#check @_root_.StandardConstrainedOptimizationProblem.IsNonlinearProgramming

#check @_root_.StandardConstrainedOptimizationProblem.isNonlinearProgramming_iff

#check @_root_.StandardConstrainedOptimizationProblem.HasQuadraticObjective

#check @_root_.StandardConstrainedOptimizationProblem.hasQuadraticObjective_iff

#check @_root_.StandardConstrainedOptimizationProblem.IsQuadraticProgramming

/-- The predicate `IsQuadraticProgramming` is proof-irrelevant. -/
instance isQuadraticProgramming_subsingleton (P : StandardConstrainedOptimizationProblem n m) :
    Subsingleton P.IsQuadraticProgramming := inferInstance

#check @_root_.StandardConstrainedOptimizationProblem.isQuadraticProgramming_iff

end StandardConstrainedOptimizationProblem

end
