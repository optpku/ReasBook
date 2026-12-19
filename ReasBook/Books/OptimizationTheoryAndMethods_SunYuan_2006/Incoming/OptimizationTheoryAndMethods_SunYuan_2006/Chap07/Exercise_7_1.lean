/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_3_extra_1
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2
import ReasLib.Optimization.Problems.Rosenbrock.LeastSquares

open Matrix

#check (_root_.Rosenbrock.Unweighted.residual : rosenbrockPoint → rosenbrockPoint)
#check (_root_.Rosenbrock.Unweighted.initialPoint : rosenbrockPoint)
#check (_root_.Rosenbrock.Unweighted.gaussNewtonFirstStep : rosenbrockPoint)
#check (_root_.Rosenbrock.Unweighted.gaussNewtonFirstIterate : rosenbrockPoint)
#check (_root_.Rosenbrock.Unweighted.gaussNewtonSecondStep : rosenbrockPoint)
#check (_root_.Rosenbrock.Unweighted.gaussNewtonSecondIterate : rosenbrockPoint)
#check (_root_.Rosenbrock.Unweighted.levenbergMarquardtStep :
  Set.Ioi (0 : ℝ) → rosenbrockPoint)
#check (_root_.Rosenbrock.Unweighted.levenbergMarquardtFirstIterate :
  Set.Ioi (0 : ℝ) → rosenbrockPoint)

open Rosenbrock.Unweighted

#check (_root_.Rosenbrock.Unweighted.objective_eq : ∀ x : rosenbrockPoint,
  nonlinearLeastSquaresObjective residual x =
    (1 / 2 : ℝ) * ((x 1 - (x 0) ^ (2 : ℕ)) ^ (2 : ℕ) + (1 - x 0) ^ (2 : ℕ)))
#check (_root_.Rosenbrock.Unweighted.residual_jacobian_eq : ∀ x : rosenbrockPoint,
  residualJacobianMatrix residual x = !![-(2 * x 0), (1 : ℝ); -(1 : ℝ), (0 : ℝ)])
#check (_root_.Rosenbrock.Unweighted.gaussNewtonFirstIterate_solvesNormalEquation :
  solvesGaussNewtonNormalEquation residual initialPoint gaussNewtonFirstIterate)
#check (_root_.Rosenbrock.Unweighted.gaussNewtonFirstIterate_eq :
  gaussNewtonFirstIterate = WithLp.toLp 2 ![(1 : ℝ), 0])
#check (_root_.Rosenbrock.Unweighted.gaussNewtonSecondIterate_solvesNormalEquation :
  solvesGaussNewtonNormalEquation residual gaussNewtonFirstIterate gaussNewtonSecondIterate)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Exercise_7_1.lean:
Chapter07 Exercise 7.1 (1): starting from `x^(0) = (0, 0)ᵀ`, two Gauss-Newton steps reach
the minimizer `(1, 1)ᵀ`. -/
#check (_root_.Rosenbrock.Unweighted.gaussNewtonSecondIterate_eq :
  gaussNewtonSecondIterate = WithLp.toLp 2 ![(1 : ℝ), 1])
#check (_root_.Rosenbrock.Unweighted.gaussNewtonSecondIterate_objective_eq_zero :
  nonlinearLeastSquaresObjective residual gaussNewtonSecondIterate = 0)
#check (_root_.Rosenbrock.Unweighted.gaussNewtonSecondIterate_isMinOn :
  IsMinOn (nonlinearLeastSquaresObjective residual) Set.univ gaussNewtonSecondIterate)

#check (_root_.Rosenbrock.Unweighted.levenbergMarquardtStep_solvesNormalEquation :
  ∀ μ : Set.Ioi (0 : ℝ), solvesLevenbergMarquardtNormalEquation
    (residualJacobianMatrix residual initialPoint)
    (leastSquaresGradient residual initialPoint).ofLp (μ : ℝ)
    (levenbergMarquardtStep μ).ofLp)

/- Chapter07 Exercise 7.1 (2): for positive damping parameter `μ`, the first
Levenberg-Marquardt iterate from `x^(0) = (0, 0)ᵀ` is `(1 / (1 + μ), 0)ᵀ`. -/
#check (_root_.Rosenbrock.Unweighted.levenbergMarquardtFirstIterate_eq :
  ∀ μ : Set.Ioi (0 : ℝ),
    levenbergMarquardtFirstIterate μ = WithLp.toLp 2 ![(1 / (1 + μ) : ℝ), 0])
