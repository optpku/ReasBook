/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Optimization.LeastSquares.NormalEquation

open Matrix

-- Chapter 7 already uses `solvesGaussNewtonNormalEquation` as the owner for normal-equation
-- satisfaction. For the damped system, the primitive data is the Jacobian and the right-hand side
-- vector `g`, while the residual-form equation is the least-squares specialization
-- `g = Jᵀ.mulVec r`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Definition_7_3_extra_1.lean
For a Jacobian matrix `J`, right-hand side vector `g`, damping parameter `μ`, and step `s`,
the Levenberg–Marquardt direction is characterized by the regularized normal equation
`(Jᵀ * J + μ • 1).mulVec s = -g`. -/
#check (_root_.solvesLevenbergMarquardtNormalEquation :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Prop)

#check (_root_.solvesLevenbergMarquardtNormalEquation_iff :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (g : Fin n → ℝ) (μ : ℝ) (s : Fin n → ℝ),
    _root_.solvesLevenbergMarquardtNormalEquation J g μ s ↔
      (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s = -g)

#check (_root_.solvesLevenbergMarquardtNormalEquation_residual_iff :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ),
    _root_.solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r) μ s ↔
      (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s = -(Jᵀ.mulVec r))
