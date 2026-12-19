/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2
import ReasLib.Optimization.LeastSquares.GaussNewtonIteration

open Matrix

-- Domain sampling for this item:
-- * primary domain: finite-dimensional nonlinear least-squares Gauss-Newton iteration data with
--   a source-faithful stopping rule;
-- * sampled declarations in the owner family:
--   `Matrix.toEuclideanLin`,
--   `SunYuanOptimizationTheoryMethods.Chap07.Theorem_7_2_2.leastSquaresGradient`,
--   `SunYuanOptimizationTheoryMethods.Chap03.Algorithm_3_2_3.
--      NewtonMethodWithLineSearch.IsTerminalIndex`,
--   `SunYuanOptimizationTheoryMethods.Chap05.Algorithm_5_7_2.LBFGSMethod.terminatedAt`;
-- * source-facing owner here: the stopping-aware Gauss-Newton iteration object;
-- * core/canonical owner reused here: the Chapter 7 least-squares gradient owner
--   `leastSquaresGradient` together with the Euclidean-space matrix action
--   `Matrix.toEuclideanLin`;
-- * primitive data here: iterate and step sequences together with the active-step normal equation
--   and update law, plus the constant-tail rule after the stopping test fires;
-- * derived API here: the stopping/active predicates, their complementarity, the terminal-index
--   view, and bundled active-step consequences.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Algorithm_7_2_1.lean

Algorithm 7.2.1 starts at `x₀` and stops when `‖J(xₖ)ᵀ r(xₖ)‖ ≤ ε`.
At an active index the step solves `J(xₖ)ᵀ J(xₖ) sₖ = -J(xₖ)ᵀ r(xₖ)` and
the next iterate is `xₖ₊₁ = xₖ + sₖ`. The iterates stay constant after stopping.
-/
#check (_root_.GaussNewton.Iteration :
  ∀ {m n : ℕ},
    (EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) →
    EuclideanSpace ℝ (Fin n) → ℝ → Type)

#check (_root_.leastSquaresGradientOfJacobian :
  ∀ {m n : ℕ},
    (EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

#check (_root_.leastSquaresGradientOfJacobian_apply :
  ∀ {m n : ℕ} (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)),
    leastSquaresGradientOfJacobian J r x = ((J x)ᵀ).toEuclideanLin (r x))

#check (_root_.leastSquaresGradientOfJacobian_eq_leastSquaresGradient :
  ∀ {m n : ℕ} (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
    (∀ x : EuclideanSpace ℝ (Fin n), J x = residualJacobianMatrix r x) →
    ∀ x : EuclideanSpace ℝ (Fin n), leastSquaresGradientOfJacobian J r x = leastSquaresGradient r x)

#check (_root_.leastSquaresGradientOfJacobian_residualJacobianMatrix :
  ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)),
    leastSquaresGradientOfJacobian (residualJacobianMatrix r) r x = leastSquaresGradient r x)

section

variable {m n : ℕ} {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
  {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {x0 : EuclideanSpace ℝ (Fin n)} {ε : ℝ}

#check (_root_.GaussNewton.Iteration.x :
  GaussNewton.Iteration J r x0 ε → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.GaussNewton.Iteration.step :
  GaussNewton.Iteration J r x0 ε → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.GaussNewton.Iteration.x_zero :
  ∀ iter : GaussNewton.Iteration J r x0 ε, iter.x 0 = x0)

#check (_root_.GaussNewton.Iteration.step_solves_normalEquation :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ),
    ε < ‖leastSquaresGradientOfJacobian J r (iter.x k)‖ →
    (((J (iter.x k))ᵀ * J (iter.x k)) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (iter.step k) =
      -leastSquaresGradientOfJacobian J r (iter.x k))

#check (_root_.GaussNewton.Iteration.next_eq_of_active :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ),
    ε < ‖leastSquaresGradientOfJacobian J r (iter.x k)‖ →
    iter.x (k + 1) = iter.x k + iter.step k)

#check (_root_.GaussNewton.Iteration.next_eq_of_terminated :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ),
    ‖leastSquaresGradientOfJacobian J r (iter.x k)‖ ≤ ε →
    iter.x (k + 1) = iter.x k)

#check (_root_.GaussNewton.Iteration.iterates :
  GaussNewton.Iteration J r x0 ε → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.GaussNewton.Iteration.iterates_apply :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ), iter.iterates k = iter.x k)

#check (_root_.GaussNewton.Iteration.terminatedAt : GaussNewton.Iteration J r x0 ε → ℕ → Prop)

#check (_root_.GaussNewton.Iteration.activeAt : GaussNewton.Iteration J r x0 ε → ℕ → Prop)

#check (_root_.GaussNewton.Iteration.terminatedAt_iff :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ),
    iter.terminatedAt k ↔ ‖leastSquaresGradientOfJacobian J r (iter.x k)‖ ≤ ε)

#check (_root_.GaussNewton.Iteration.activeAt_iff :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ),
    iter.activeAt k ↔ ε < ‖leastSquaresGradientOfJacobian J r (iter.x k)‖)

#check (_root_.GaussNewton.Iteration.activeAt_iff_not_terminatedAt :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ), iter.activeAt k ↔ ¬ iter.terminatedAt k)

#check (_root_.GaussNewton.Iteration.next_eq_of_terminatedAt :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ),
    iter.terminatedAt k → iter.x (k + 1) = iter.x k)

#check (_root_.GaussNewton.Iteration.terminatedAt_succ :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) {k : ℕ}, iter.terminatedAt k → iter.terminatedAt (k + 1))

#check (_root_.GaussNewton.Iteration.eq_of_terminated_le :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) {k t : ℕ},
    iter.terminatedAt k → k ≤ t → iter.x t = iter.x k)

#check (_root_.GaussNewton.Iteration.IsTerminalIndex : GaussNewton.Iteration J r x0 ε → ℕ → Prop)

#check (_root_.GaussNewton.Iteration.isTerminalIndex_iff :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ),
    iter.IsTerminalIndex k ↔ iter.terminatedAt k ∧ ∀ t : ℕ, k ≤ t → iter.x t = iter.x k)

#check (_root_.GaussNewton.Iteration.isTerminalIndex_of_terminated :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) {k : ℕ}, iter.terminatedAt k → iter.IsTerminalIndex k)

#check (_root_.GaussNewton.Iteration.stepSpec :
  ∀ (iter : GaussNewton.Iteration J r x0 ε) (k : ℕ), iter.activeAt k →
    (((J (iter.x k))ᵀ * J (iter.x k)) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (iter.step k) =
      -leastSquaresGradientOfJacobian J r (iter.x k) ∧
    iter.x (k + 1) = iter.x k + iter.step k)

end
