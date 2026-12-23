/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2.DifferentialData
import ReasLib.Optimization.LeastSquares.LevenbergMarquardt.Armijo

open Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_6/ArmijoSequence.lean

A scaled Levenberg–Marquardt sequence with Armijo backtracking records the fixed search
parameters and the damping, geometric step length, least accepted exponent, and update at
each iterate.
-/
#check (_root_.LevenbergMarquardt.ArmijoRun :
  ∀ {m n : ℕ},
    (EuclideanSpace ℝ (Fin n) → ℝ) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) →
    (EuclideanSpace ℝ (Fin n) → MatrixN n) →
    (ℕ → EuclideanSpace ℝ (Fin n)) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℕ) → Type)

#check (_root_.LevenbergMarquardt.ArmijoRun.mk :
  ∀ {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → MatrixN n}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (β σ : ℝ),
    (∀ k : ℕ, 0 < μ k) →
    (∀ k : ℕ, Matrix.IsPositiveDefiniteDiagonalMatrix (D (x k))) →
    (∀ k : ℕ, α k = β ^ mIndex k) →
    (∀ k : ℕ, IsArmijoIndex f (x k)
      (scaledLevenbergMarquardtDirection J r D (μ k) (x k)) (g (x k)) β σ 1 (mIndex k)) →
    (∀ k : ℕ, x (k + 1) = x k + α k • scaledLevenbergMarquardtDirection J r D (μ k) (x k)) →
    LevenbergMarquardt.ArmijoRun f g J r D x μ α mIndex)

/- The regularized normal matrix is `Jᵀ * J + μ • D`. It is positive definite when
`D` is diagonal with strictly positive entries and `μ` is positive. -/
#check (_root_.Matrix.regularizedNormal :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → MatrixN n → ℝ → MatrixN n)

#check (_root_.Matrix.IsPositiveDefiniteDiagonalMatrix :
  ∀ {n : ℕ}, MatrixN n → Prop)

#check (_root_.Matrix.regularizedNormal_posDef :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (D : MatrixN n),
    Matrix.IsPositiveDefiniteDiagonalMatrix D → ∀ {μ : ℝ}, 0 < μ →
      (Matrix.regularizedNormal J D μ).PosDef)

#check (_root_.scaledLevenbergMarquardtDirection :
  ∀ {m n : ℕ},
    (EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) →
    (EuclideanSpace ℝ (Fin n) → MatrixN n) → ℝ →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

#check (_root_.LevenbergMarquardt.scaledDirection_eq :
  ∀ {m n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) → MatrixN n) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)),
    scaledLevenbergMarquardtDirection J r D μ x =
      -((((Matrix.regularizedNormal (J x) (D x) μ)⁻¹) * (J x)ᵀ) :
          Matrix (Fin n) (Fin m) ℝ).toEuclideanLin
        (r x))

#check (_root_.LevenbergMarquardt.ArmijoRun.armijoParameters :
  ∀ {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → MatrixN n}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (run : LevenbergMarquardt.ArmijoRun f g J r D x μ α mIndex) (_ : ℕ),
    ArmijoParameters run.β run.σ 1)

#check (_root_.LevenbergMarquardt.ArmijoRun.acceptsAtExponent :
  ∀ {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → MatrixN n}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (run : LevenbergMarquardt.ArmijoRun f g J r D x μ α mIndex) (k : ℕ),
    armijoAcceptsAtExponent f (x k)
      (scaledLevenbergMarquardtDirection J r D (μ k) (x k)) (g (x k))
      run.β run.σ 1 (mIndex k))

#check (_root_.LevenbergMarquardt.ArmijoRun.isLeastAcceptedExponent :
  ∀ {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → MatrixN n}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (run : LevenbergMarquardt.ArmijoRun f g J r D x μ α mIndex) (k : ℕ),
    IsLeast
      {j : ℕ | armijoAcceptsAtExponent f (x k)
        (scaledLevenbergMarquardtDirection J r D (μ k) (x k)) (g (x k))
        run.β run.σ 1 j}
      (mIndex k))

#check (_root_.LevenbergMarquardt.ArmijoRun.normalMatrix_posDef :
  ∀ {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : EuclideanSpace ℝ (Fin n) → MatrixN n}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
    (_ : LevenbergMarquardt.ArmijoRun f g J r D x μ α mIndex) (k : ℕ),
    (Matrix.regularizedNormal (J (x k)) (D (x k)) (μ k)).PosDef)
