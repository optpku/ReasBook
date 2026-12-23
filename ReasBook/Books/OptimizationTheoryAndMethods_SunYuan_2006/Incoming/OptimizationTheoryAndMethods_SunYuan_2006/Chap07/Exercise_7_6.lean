/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Algorithm_7_3_9
import ReasLib.Optimization.LeastSquares.LevenbergMarquardt.DampingLimits

open Filter Matrix NormedSpace

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Exercise_7_6.lean
Part (1). At a fixed least-squares iterate, the Levenberg–Marquardt directions
for a full-column-rank Jacobian converge to the Gauss–Newton direction as
damping tends to zero through positive values.
-/
#check (_root_.LevenbergMarquardt.tendsto_step_nhdsWithin_zero :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (s : ℝ → EuclideanSpace ℝ (Fin n)),
    Function.Injective (Matrix.toEuclideanLin J) →
    (∀ ⦃μ : ℝ⦄, 0 ≤ μ → solvesLevenbergMarquardtNormalEquation
      J (trustRegionLevenbergMarquardtGradient J r).ofLp μ (s μ).ofLp) →
    Tendsto s (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds (s 0)))

/- Part (2). At a fixed least-squares iterate, the normalized Levenberg–Marquardt
directions converge to the normalized steepest-descent direction as damping
tends to positive infinity. -/
#check (_root_.LevenbergMarquardt.tendsto_normalize_step_atTop :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (s : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ ⦃μ : ℝ⦄, 0 < μ → solvesLevenbergMarquardtNormalEquation
      J (trustRegionLevenbergMarquardtGradient J r).ofLp μ (s μ).ofLp) →
    Tendsto (fun μ ↦ normalize (s μ)) atTop
      (nhds (normalize (-trustRegionLevenbergMarquardtGradient J r))))

#check (_root_.Matrix.mulVec_injective_of_toEuclideanLin_injective :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ),
    Function.Injective (Matrix.toEuclideanLin J) → Function.Injective J.mulVec)

#check (_root_.Matrix.posDef_transpose_mul_self_of_injective :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ),
    Function.Injective (Matrix.toEuclideanLin J) → (Jᵀ * J).PosDef)

#check (_root_.Matrix.eq_neg_inv_toEuclideanLin_of_mulVec_eq :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g step : EuclideanSpace ℝ (Fin n)),
    IsUnit A → A.mulVec step.ofLp = -g.ofLp → step = -Matrix.toEuclideanLin A⁻¹ g)

#check (_root_.LevenbergMarquardt.step_eq_neg_inv_of_nonneg :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (step : EuclideanSpace ℝ (Fin n)),
    Function.Injective (Matrix.toEuclideanLin J) →
    ∀ {μ : ℝ}, 0 ≤ μ →
      solvesLevenbergMarquardtNormalEquation
        J (trustRegionLevenbergMarquardtGradient J r).ofLp μ step.ofLp →
      step = -Matrix.toEuclideanLin ((Jᵀ * J + μ • 1)⁻¹)
        (trustRegionLevenbergMarquardtGradient J r))

#check (_root_.LevenbergMarquardt.smul_step_eq_neg_inv :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (step : EuclideanSpace ℝ (Fin n)) {μ : ℝ}, 0 < μ →
    solvesLevenbergMarquardtNormalEquation
      J (trustRegionLevenbergMarquardtGradient J r).ofLp μ step.ofLp →
    μ • step = -Matrix.toEuclideanLin ((μ⁻¹ • (Jᵀ * J) + 1)⁻¹)
      (trustRegionLevenbergMarquardtGradient J r))

#check (_root_.Filter.Tendsto.normalize_of_ne_zero :
  ∀ {n : ℕ} {α : Type*} {F : Filter α} {u : α → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)}, Tendsto u F (nhds v) → v ≠ 0 →
    Tendsto (fun x ↦ normalize (u x)) F (nhds (normalize v)))
