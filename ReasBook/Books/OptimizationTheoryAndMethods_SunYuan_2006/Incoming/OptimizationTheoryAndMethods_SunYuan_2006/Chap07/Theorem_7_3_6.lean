/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Order.Filter.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_1_extra_1
import ReasLib.Analysis.Calculus.LeastSquares.Derivatives
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2.DifferentialData
import ReasLib.Optimization.LeastSquares.NormalEquation
import ReasLib.Optimization.LeastSquares.LevenbergMarquardt.Armijo
import ReasLib.Optimization.LineSearch.Profile
import ReasLib.Optimization.LeastSquares.LevenbergMarquardt.Convergence

open Filter

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_6.lean
Theorem 7.3.6 gives vanishing of the least-squares gradient at the accumulation point.
-/
#check (_root_.LevenbergMarquardt.ArmijoRun.leastSquaresGradient_eq_zero :
  ∀ {m n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (_run :
      LevenbergMarquardt.ArmijoRun
        (nonlinearLeastSquaresObjective r) (leastSquaresGradient r)
        (residualJacobianMatrix r) r D x μ α mIndex)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (_hφ : StrictMono φ)
    (_hxStar : Tendsto (x ∘ φ) atTop (nhds xStar))
    (_hr : ContDiffAt ℝ 1 r xStar)
    (_hJacobian_run : ∀ k : ℕ, DifferentiableAt ℝ r (x k))
    (_hP : P.PosDef)
    (_hP_lim :
      Tendsto
        (fun i : ℕ ↦
          gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))
        atTop (nhds P)),
    leastSquaresGradient r xStar = 0)

#check (_root_.LevenbergMarquardt.ArmijoRun.isCriticalPoint :
  ∀ {m n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (_run :
      LevenbergMarquardt.ArmijoRun
        (nonlinearLeastSquaresObjective r) (leastSquaresGradient r)
        (residualJacobianMatrix r) r D x μ α mIndex)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (_hφ : StrictMono φ)
    (_hxStar : Tendsto (x ∘ φ) atTop (nhds xStar))
    (_hr : ContDiffAt ℝ 1 r xStar)
    (_hJacobian_run : ∀ k : ℕ, DifferentiableAt ℝ r (x k))
    (_hP : P.PosDef)
    (_hP_lim :
      Tendsto
        (fun i : ℕ ↦
          gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))
        atTop (nhds P)),
    ReasLib.IsCriticalPoint ℝ (nonlinearLeastSquaresObjective r) xStar)

#check (_root_.LevenbergMarquardt.ArmijoRun.objectiveGradient_eq_zero :
  ∀ {m n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (_run :
      LevenbergMarquardt.ArmijoRun
        (nonlinearLeastSquaresObjective r) (leastSquaresGradient r)
        (residualJacobianMatrix r) r D x μ α mIndex)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (_hφ : StrictMono φ)
    (_hxStar : Tendsto (x ∘ φ) atTop (nhds xStar))
    (_hr : ContDiffAt ℝ 1 r xStar)
    (_hJacobian_run : ∀ k : ℕ, DifferentiableAt ℝ r (x k))
    (_hP : P.PosDef)
    (_hP_lim :
      Tendsto
        (fun i : ℕ ↦
          gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • D (x (φ i)))
        atTop (nhds P)),
    gradient (nonlinearLeastSquaresObjective r) xStar = 0)
