/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_1_extra_1
import ReasLib.Optimization.Applications.CoupledQuadratic

open ReasLib.Optimization

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Exercise_3_1.lean
The quadratic objective is `x ↦ (3 / 2) * x₀^2 + (1 / 2) * x₁^2 - x₀ * x₁ - 2 * x₀`.
The exercise compares exact steepest descent and Newton iteration from `(-2, 4)`.
-/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.objective :
    EuclideanSpace ℝ (Fin 2) → ℝ)

/- The initial point `(-2, 4)` used in Exercise 3.1. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.initialPoint :
    EuclideanSpace ℝ (Fin 2))

/- The minimizer candidate `(1, 1)` for `chapter03Exercise31Objective`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.minimizer :
    EuclideanSpace ℝ (Fin 2))

/- The exact first steepest-descent step size `5 / 17` used from `(-2, 4)`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.steepestDescentStepSize :
    ℝ)

/- The first steepest-descent iterate `(26 / 17, 38 / 17)` reported in Exercise 3.1. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.steepestDescentFirstIterate :
    EuclideanSpace ℝ (Fin 2))

/- The Hessian matrix `[[3, -1], [-1, 1]]` of `chapter03Exercise31Objective`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.hessian :
    Matrix (Fin 2) (Fin 2) ℝ)

/- The linear term vector `(-2, 0)` in the coordinate gradient formula. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.linearTermVector :
    EuclideanSpace ℝ (Fin 2))

/- Helper for Chapter03 Exercise 3.1: the constant Hessian matrix is symmetric. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.hessian_isSymm :
    CoupledQuadratic.hessian.IsSymm)

/- Helper for Chapter03 Exercise 3.1: before rewriting coordinates, the gradient is the
matrix-vector affine form `H x + (-2, 0)`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.hasGradientAt_matrix :
    ∀ (x : EuclideanSpace ℝ (Fin 2)),
    HasGradientAt
      CoupledQuadratic.objective
      (Matrix.toEuclideanLin CoupledQuadratic.hessian x +
        CoupledQuadratic.linearTermVector)
      x)

/- Helper for Chapter03 Exercise 3.1: the objective has the explicit coordinate gradient used
in the steepest-descent and Newton computations. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.hasGradientAt_objective :
    ∀ (x : EuclideanSpace ℝ (Fin 2)),
    HasGradientAt
      CoupledQuadratic.objective
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(3 * x 0 - x 1 - 2 : ℝ), x 1 - x 0])
      x)

/- Helper for Chapter03 Exercise 3.1: the gradient of the objective is the explicit affine map
`x ↦ (3 x₀ - x₁ - 2, x₁ - x₀)`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.gradient_objective :
    ∀ (x : EuclideanSpace ℝ (Fin 2)),
    gradient CoupledQuadratic.objective x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(3 * x 0 - x 1 - 2 : ℝ), x 1 - x 0])

/- Helper for Chapter03 Exercise 3.1: completing the square around `(1, 1)` rewrites the
objective as its minimum value `-1` plus two nonnegative error terms. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.objective_eq_completedSquare :
    ∀ (x : EuclideanSpace ℝ (Fin 2)),
    CoupledQuadratic.objective x =
      (-1 : ℝ) + (x 0 - 1) ^ (2 : ℕ) +
        (1 / 2 : ℝ) * ((x 0 - 1) - (x 1 - 1)) ^ (2 : ℕ))

/- The Hessian matrix from Exercise 3.1 is positive definite. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.hessian_posDef :
    CoupledQuadratic.hessian.PosDef)

/- The Newton direction `(3, -3)` reported at the initial point `(-2, 4)`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.initialNewtonDirection :
    EuclideanSpace ℝ (Fin 2))

/- The quadratic objective from Exercise 3.1 is minimized on `Set.univ` at `(1, 1)`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.minimizer_isMinOn :
    IsMinOn CoupledQuadratic.objective Set.univ CoupledQuadratic.minimizer)

/- Helper for Chapter03 Exercise 3.1: the exact steepest-descent line-search profile from
`(-2, 4)` is a positive multiple of a square centered at `5 / 17`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.profile_eq_completedSquare :
    ∀ (α : ℝ),
    LineSearch.profile
      CoupledQuadratic.objective
      CoupledQuadratic.initialPoint
      (GradientDescent.direction CoupledQuadratic.objective CoupledQuadratic.initialPoint) α =
      (-8 / 17 : ℝ) + 306 * (α - 5 / 17) ^ (2 : ℕ))

/- The exact steepest-descent line-search step from `(-2, 4)` along the steepest descent
direction is `5 / 17`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.exactLineSearch :
    IsExactLineSearchStepOnNonnegativeRay
      CoupledQuadratic.objective
      CoupledQuadratic.initialPoint
      (GradientDescent.direction
        CoupledQuadratic.objective CoupledQuadratic.initialPoint)
      CoupledQuadratic.steepestDescentStepSize)

/- Chapter03 Exercise 3.1 (1): the exact steepest-descent update from `(-2, 4)` is
`(26 / 17, 38 / 17)`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.steepestDescent_update :
    GradientDescent.update CoupledQuadratic.objective
        CoupledQuadratic.steepestDescentStepSize CoupledQuadratic.initialPoint =
      CoupledQuadratic.steepestDescentFirstIterate)

/- Helper for Chapter03 Exercise 3.1: the reported vector `(3, -3)` already solves the Newton
linear system at the initial point, so it is a Newton direction there. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.initialNewtonDirection_solves :
    Newton.IsMatrixDirectionAt
      CoupledQuadratic.objective
      CoupledQuadratic.initialPoint
      (fun _ ↦ CoupledQuadratic.hessian)
      CoupledQuadratic.initialNewtonDirection)

/- The Newton direction at `(-2, 4)` is the reported vector `(3, -3)`. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.matrixDirection_eq :
    Newton.matrixDirection
        CoupledQuadratic.objective
        CoupledQuadratic.initialPoint
        (fun _ ↦ CoupledQuadratic.hessian) =
      CoupledQuadratic.initialNewtonDirection)

/- Chapter03 Exercise 3.1 (2): the Newton update from `(-2, 4)` reaches the minimizer `(1, 1)`
in one step. -/
#check (_root_.ReasLib.Optimization.CoupledQuadratic.newton_update :
    Newton.matrixUpdate
        CoupledQuadratic.objective
        CoupledQuadratic.initialPoint
        (fun _ ↦ CoupledQuadratic.hessian) =
      CoupledQuadratic.minimizer)
