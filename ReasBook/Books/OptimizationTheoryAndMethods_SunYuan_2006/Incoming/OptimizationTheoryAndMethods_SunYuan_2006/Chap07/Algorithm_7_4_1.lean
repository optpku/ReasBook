/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LeastSquares.LevenbergMarquardt

open Matrix

-- Semantic recall: `lean_leansearch` surfaced only generic nonlinear-operator results, so this
-- item keeps the source-facing Levenberg-Marquardt iteration directly on the local matrix and
-- Euclidean-space API already used elsewhere in Chapter 7.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Algorithm_7_4_1.lean
Chapter07 Algorithm 7.4.1 specifies one scaled Levenberg–Marquardt iteration.
-/
#check (@_root_.LevenbergMarquardt.Iteration :
  ∀ {m n : ℕ},
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) →
    (EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) →
    EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ → Type)

#check (@_root_.LevenbergMarquardt.Iteration.mk :
  ∀ {m n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} {Dk : Matrix (Fin n) (Fin n) ℝ}
    (mu : ℝ) (step xNext : EuclideanSpace ℝ (Fin n))
    (deltaNext : ℝ) (scalingMatrixNext : Matrix (Fin n) (Fin n) ℝ),
    0 < Δk →
    IsPositiveDefiniteDiagonalMatrix Dk →
    0 ≤ mu →
    (((J xk)ᵀ * J xk + mu • Dk).mulVec step.ofLp = -((J xk)ᵀ.mulVec (r xk).ofLp)) →
    (if mu = 0 then ‖Dk.mulVec step.ofLp‖ ≤ Δk else ‖Dk.mulVec step.ofLp‖ = Δk) →
    0 < deltaNext →
    IsPositiveDefiniteDiagonalMatrix scalingMatrixNext →
    (‖r (xk + step)‖ ≤ ‖r xk‖ → xNext = xk + step) →
    (¬ ‖r (xk + step)‖ ≤ ‖r xk‖ → xNext = xk) →
    _root_.LevenbergMarquardt.Iteration r J xk Δk Dk)

/- The original coercion returned the accepted or rejected next iterate. -/
#check (@_root_.LevenbergMarquardt.Iteration.xNext :
  ∀ {m n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} {Dk : Matrix (Fin n) (Fin n) ℝ},
    _root_.LevenbergMarquardt.Iteration r J xk Δk Dk → EuclideanSpace ℝ (Fin n))
