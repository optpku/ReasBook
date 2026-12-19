/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_16
import Mathlib.Tactic.Recall
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7

noncomputable section
open scoped BigOperators Gradient
section Chapter08Theorem827
variable {n m : ℕ} {E I : Set (Fin m)}
local notation "Point" => Fin n → ℝ
local notation "EPoint" => EuclideanSpace ℝ (Fin n)
namespace ConstrainedOptimizationProblem

-- S-062-L106
recall _root_.ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum (problem : _root_.ConstrainedOptimizationProblem n m E I)
    (xStar : Point) (lambda : Fin m → ℝ)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasConstraintGradientsAt xStar) :
    ∇ (problem.euclideanLagrangian lambda) (WithLp.toLp 2 xStar) =
      gradient problem.euclideanObjective (WithLp.toLp 2 xStar) -
        ∑ i : Fin m, lambda i • gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar)

end ConstrainedOptimizationProblem
end Chapter08Theorem827
end

noncomputable section
section Chapter08Theorem8216
variable {n m : ℕ} {E I : Set (Fin m)}
local notation "Point" => Fin n → ℝ
local notation "EPoint" => EuclideanSpace ℝ (Fin n)
open scoped BigOperators Gradient
namespace ConstrainedOptimizationProblem

-- S-062-L124
recall _root_.ConstrainedOptimizationProblem.IsFritzJohnPoint.toIsKKTPoint {problem : ConstrainedOptimizationProblem n m E I}
    {xStar : Point} {lambdaZero : ℝ} {lambda : Fin m → ℝ}
    (h : problem.IsFritzJohnPoint xStar lambdaZero lambda)
    (hlambdaZero : 0 < lambdaZero) :
    problem.IsKKTPoint xStar (fun i ↦ lambda i / lambdaZero)

end ConstrainedOptimizationProblem
end Chapter08Theorem8216
end

noncomputable section
section Chapter08Theorem8216
variable {n m : ℕ} {E I : Set (Fin m)}
local notation "Point" => Fin n → ℝ
local notation "EPoint" => EuclideanSpace ℝ (Fin n)
open scoped BigOperators Gradient

-- S-062-L156
recall _root_.exists_fritzJohnMultipliers_of_isLocalMinOn (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point) (D : Set Point)
    (hxStar : xStar ∈ problem)
    (h_localMin : IsLocalMinOn problem.objective problem.feasibleSet xStar)
    (hD_open : IsOpen D)
    (hD_feasible : problem.feasibleSet ⊆ D)
    (h_objectiveContDiffOn : ContDiffOn ℝ 1 problem.objective D)
    (h_constraintContDiffOn : ∀ i, ContDiffOn ℝ 1 (problem.constraint i) D) :
    ∃ lambdaZero : ℝ, ∃ lambda : Fin m → ℝ,
      problem.IsFritzJohnPoint xStar lambdaZero lambda

end Chapter08Theorem8216
end
