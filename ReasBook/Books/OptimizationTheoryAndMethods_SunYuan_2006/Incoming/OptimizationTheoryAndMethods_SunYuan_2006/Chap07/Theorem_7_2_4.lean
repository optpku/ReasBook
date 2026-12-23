/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_3
import ReasLib.Analysis.Matrix.FrobeniusOperatorNorm
import ReasLib.Optimization.LeastSquares.GaussNewton

open Filter Matrix
open scoped LeastSquares Matrix.Norms.Elementwise

/- Under the quantitative hypotheses of Theorem 7.2.2, a Gauss–Newton orbit converging to a zero
of the residual has Q-quadratic convergence. The zero residual minimizes the least-squares
objective globally and removes the linear error term. The rate uses the canonical Chapter 3
predicate and the least-squares data use the Chapter 7 definitions. -/
#check (@_root_.GaussNewton.quadraticConvergence_of_zeroResidual :
    ∀ {m n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n))
    (hResidualC2 : ContDiff ℝ 2 r)
    (hStep : ∀ k : ℕ, solvesGaussNewtonNormalEquation r (x k) (x (k + 1)))
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hNormalMatrixPosDef :
      ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin n),
        y ∈ Metric.ball xStar δ →
          (gaussNewtonNormalMatrix r y).PosDef)
    (hHessianLipschitz :
      ∃ δ > 0, ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xStar δ →
        y ∈ Metric.ball xStar δ →
          ‖G[r](x) - G[r](y)‖ ≤ L * ‖x - y‖)
    (hInverseLipschitz :
      ∃ δ > 0, ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xStar δ →
        y ∈ Metric.ball xStar δ →
          ‖(gaussNewtonNormalMatrix r x)⁻¹ - (gaussNewtonNormalMatrix r y)⁻¹‖ ≤
            L * ‖x - y‖)
    (hResidualZero : r xStar = 0),
    HasQuadraticConvergenceTo x xStar)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_2_4.lean
Chapter07 Theorem 7.2.4. With the geometric and regularity hypotheses of Theorem 7.2.3, a zero
residual makes the residual-linearization condition automatic with coefficient zero. Positive
definiteness of the normal matrix at `xStar` then suffices for local existence of Gauss–Newton
orbits in `D` with Q-quadratic convergence. -/
#check (@_root_.GaussNewton.exists_quadraticConvergence_of_zeroResidual :
    ∀ {m n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) (α γ : ℝ)
    (hOpen : IsOpen D)
    (hConvex : Convex ℝ D)
    (hxStar : xStar ∈ D)
    (hResidualC2 : ContDiffOn ℝ 2 r D)
    (hJLipschitz :
      ∀ x ∈ D, ∀ y ∈ D,
        ‖(Matrix.toEuclideanLin
            (J[r](x) - J[r](y))).toContinuousLinearMap‖ ≤
          γ * ‖x - y‖)
    (hJBound :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖(Matrix.toEuclideanLin (J[r](x))).toContinuousLinearMap‖ ≤ α)
    (hGramPosDef : (gaussNewtonNormalMatrix r xStar).PosDef)
    (hResidualZero : r xStar = 0),
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x0 : EuclideanSpace ℝ (Fin n), x0 ∈ Metric.ball xStar ε →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
          x 0 = x0 ∧
            (∀ k : ℕ, x k ∈ D) ∧
            (∀ k : ℕ, solvesGaussNewtonNormalEquation r (x k) (x (k + 1))) ∧
            HasQuadraticConvergenceTo x xStar)
