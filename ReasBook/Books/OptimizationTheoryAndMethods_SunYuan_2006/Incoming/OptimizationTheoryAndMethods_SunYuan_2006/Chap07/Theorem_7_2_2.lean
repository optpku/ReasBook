/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Sequences
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_22
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_4
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2.DifferentialData
import ReasLib.Optimization.LeastSquares.NormalEquation
import ReasLib.Optimization.LeastSquares.GaussNewton

open Filter Matrix
open scoped LeastSquares Matrix.Norms.L2Operator

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_2_2.lean
Chapter07 Theorem 7.2.2: let `f(x) = nonlinearLeastSquaresObjective r x = (1 / 2) * ‖r x‖^2`,
assume `r ∈ C²`, `xStar` is a local minimizer of the nonlinear least-squares
problem, the Gauss-Newton iterates `x k` converge to `xStar`, `J(xStar)ᵀ * J(xStar)` is positive
definite, the normal matrix remains positive definite in a neighborhood of `xStar`, and both
`G(x) = leastSquaresHessianMatrix r x` and
`(J(x)ᵀ * J(x))⁻¹ = (gaussNewtonNormalMatrix r x)⁻¹` are Lipschitz in a neighborhood of `xStar`.
Then the one-step error satisfies the source bound, with the matrix norms in the linear
coefficient interpreted as Euclidean (`ℓ₂`) operator norms,
`‖x_(k+1) - xStar‖ ≤ ‖(J(xStar)ᵀ * J(xStar))⁻¹‖ * ‖S(xStar)‖ * ‖x_k - xStar‖ +
O(‖x_k - xStar‖^2)` in the standard eventual-inequality form. -/
#check (_root_.gaussNewton_errorNorm_eventually_le_linear_plus_quadratic :
    ∀ {m n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n))
    (hResidualC2 : ContDiff ℝ 2 r)
    (hLocalMin : IsLocalMin (nonlinearLeastSquaresObjective r) xStar)
    (hStep : ∀ k : ℕ, solvesGaussNewtonNormalEquation r (x k) (x (k + 1)))
    (hGramPosDef : (gaussNewtonNormalMatrix r xStar).PosDef)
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
            L * ‖x - y‖),
    ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      ‖x (k + 1) - xStar‖ ≤
        gaussNewtonLinearErrorCoefficient r xStar * ‖x k - xStar‖ +
          C * ‖x k - xStar‖ ^ (2 : ℕ))
