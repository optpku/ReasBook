/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Order.Monotone.Basic
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_3_extra_1
import ReasLib.Optimization.LeastSquares.Damping

open Matrix

-- Domain sampling:
-- * source-facing owner: `solvesLevenbergMarquardtNormalEquation`
-- * sampled project declarations in this domain:
--   `solvesLevenbergMarquardtNormalEquation`
--   `levenbergMarquardtAngle_antitoneOn`
--   `levenbergMarquardtRegularizedNormalMatrix`
-- * core/canonical owner in this chapter: the regularized normal-equation relation, with the
--   matrix family `Jᵀ * J + μ • 1` only as supporting data
-- * primitive data: the Jacobian `J`, residual vector `r`, and a family of steps solving the
--   regularized normal equations on the genuine positive damping domain
-- * derived API removed here: the redundant total inverse-based step definition on all `μ : ℝ`
--   whose values outside the positive regime were not source-faithful

#check (_root_.LevenbergMarquardt.normalMatrix_posDef :
  ∀ {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) {μ : ℝ} (_ : 0 < μ),
      (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)

#check (_root_.LevenbergMarquardt.quadratic_gap :
  ∀ {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (g : Fin n → ℝ) (s x : EuclideanSpace ℝ (Fin n)) {μ : ℝ}
    (_ : 0 < μ)
    (_ : solvesLevenbergMarquardtNormalEquation J g μ s),
      let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)
      (((x ⬝ᵥ A.mulVec x) / 2 + g ⬝ᵥ x) -
          ((s ⬝ᵥ A.mulVec s) / 2 + g ⬝ᵥ s)) =
        ((x - s) ⬝ᵥ A.mulVec (x - s)) / 2)

#check (_root_.LevenbergMarquardt.quadratic_strict_min :
  ∀ {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (g : Fin n → ℝ) (s x : EuclideanSpace ℝ (Fin n)) {μ : ℝ}
    (_ : 0 < μ)
    (_ : solvesLevenbergMarquardtNormalEquation J g μ s)
    (_ : x ≠ s),
      ((s ⬝ᵥ ((Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec s)) / 2 + g ⬝ᵥ s) <
        ((x ⬝ᵥ ((Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x)) / 2 + g ⬝ᵥ x))

#check (_root_.LevenbergMarquardt.quadratic_damping_shift :
  ∀ {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (g : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (μ₁ μ₂ : ℝ),
      ((x ⬝ᵥ ((Jᵀ * J + μ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x)) / 2 + g ⬝ᵥ x) =
        ((x ⬝ᵥ ((Jᵀ * J + μ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x)) / 2 + g ⬝ᵥ x) +
          ((μ₂ - μ₁) / 2) * ‖x‖ ^ 2)

#check (_root_.LevenbergMarquardt.step_ne_of_damping_lt :
  ∀ {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (s : ℝ → EuclideanSpace ℝ (Fin n))
    (_ : Jᵀ.mulVec r ≠ 0)
    (_ :
      ∀ ⦃μ : ℝ⦄, 0 < μ → solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r) μ (s μ))
    {μ₁ μ₂ : ℝ} (_ : 0 < μ₁) (_ : 0 < μ₂) (_ : μ₁ < μ₂),
      s μ₁ ≠ s μ₂)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_1.lean -/
#check (_root_.LevenbergMarquardt.step_norm_strictAntiOn :
  ∀ {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (s : ℝ → EuclideanSpace ℝ (Fin n))
    (_ : Jᵀ.mulVec r ≠ 0)
    (_ :
      ∀ ⦃μ : ℝ⦄, 0 < μ → solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r) μ (s μ)),
      StrictAntiOn (fun μ : ℝ ↦ ‖s μ‖) (Set.Ioi 0))
