/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Sequences
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_10
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2
import ReasLib.Analysis.Convergence.QRate
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2
import ReasLib.Optimization.LeastSquares.GaussNewton

open Matrix
open scoped LeastSquares

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_2_3.lean
Chapter07 Theorem 7.2.3: under the source assumptions on the open convex set `D`, the
residual map `r` is `C²` on `D`, the Jacobian `J(x)` satisfies `(7.2.16)` and `(7.2.17)`, the
stationarity condition is `g(xStar) = 0`, the smallest-eigenvalue hypothesis is imposed on
`gaussNewtonNormalMatrix r xStar`, and the gap hypotheses `0 ≤ σ`, `1 < c`, and
`c * σ < lam` hold. Then there exists a radius `ε > 0` such that every
`x0 ∈ Metric.ball xStar ε` admits a Gauss-Newton iterate family `x_k` staying in `D`, solving
the canonical normal equation at each step, converging linearly to `xStar` in the canonical
sense `HasLinearConvergenceTo x xStar`, satisfying the source estimates `(7.2.18)` and
`(7.2.19)`, and strictly decreasing the error norm whenever the current iterate is not already
the fixed point `xStar`. -/
#check (@_root_.GaussNewton.exists_linearConvergence_of_smallestEigenvalueGap :
  ∀ {m n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) (lam σ α γ c : ℝ)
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
    (hσ_nonneg : 0 ≤ σ)
    (hStationary : g[r](xStar) = 0)
    (hSmallest :
      IsLeast (spectrum ℝ (gaussNewtonNormalMatrix r xStar)) lam)
    (hResidualLinearization :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ D →
        ‖Matrix.toEuclideanLin
            ((J[r](x) - J[r](xStar))ᵀ) (r xStar)‖ ≤
          σ * ‖x - xStar‖)
    (hc_lower : 1 < c)
    (hc_upper : c * σ < lam),
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x0 : EuclideanSpace ℝ (Fin n), x0 ∈ Metric.ball xStar ε →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
          x 0 = x0 ∧
            (∀ k : ℕ, x k ∈ D) ∧
            (∀ k : ℕ, solvesGaussNewtonNormalEquation r (x k) (x (k + 1))) ∧
            HasLinearConvergenceTo x xStar ∧
            (∀ k : ℕ,
              ‖x (k + 1) - xStar‖ ≤
                (c * σ / lam) * ‖x k - xStar‖ +
                  (c * α * γ / (2 * lam)) * ‖x k - xStar‖ ^ (2 : ℕ)) ∧
            (∀ k : ℕ,
              ‖x (k + 1) - xStar‖ ≤
                ((c * σ + lam) / (2 * lam)) * ‖x k - xStar‖) ∧
            ∀ k : ℕ, x k ≠ xStar → ‖x (k + 1) - xStar‖ < ‖x k - xStar‖)
