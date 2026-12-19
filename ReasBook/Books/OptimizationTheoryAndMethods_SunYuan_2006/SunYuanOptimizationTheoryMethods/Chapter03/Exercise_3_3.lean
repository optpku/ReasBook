/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import SunYuanOptimizationTheoryMethods.Computations.Endpoints

noncomputable section

open scoped Matrix

section

local notation "Point" => EuclideanSpace ℝ (Fin 4)

/-- Convert an angle measured in degrees to radians. -/
private def degreesToRadians (θ : ℝ) : ℝ :=
  θ * Real.pi / 180

/-- The symmetric matrix `A` from the quartic Newton test problem. -/
def quarticNewtonTestMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(5 : ℝ), 1, 0, 1 / 2;
    1, 4, 1 / 2, 0;
    0, 1 / 2, 3, 0;
    1 / 2, 0, 0, 2]

/-- The quadratic form `xᵀ A x` attached to `quarticNewtonTestMatrix`. -/
def quarticNewtonTestQuadraticForm (x : Point) : ℝ :=
  inner ℝ x (quarticNewtonTestMatrix.toEuclideanLin x)

/-- Chapter03 Exercise 3.3: the objective
`f(x) = 1 / 2 * ‖x‖^2 + σ / 4 * (xᵀ A x)^2` on `ℝ⁴`, where
`A = quarticNewtonTestMatrix` and `xᵀ A x` is formalized as
`quarticNewtonTestQuadraticForm x`. -/
def quarticNewtonTestObjective (σ : ℝ) (x : Point) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) +
    (σ / 4) * (quarticNewtonTestQuadraticForm x) ^ (2 : ℕ)

/-- Expand `quarticNewtonTestObjective` into its defining quartic formula. -/
theorem quarticNewtonTestObjective_def (σ : ℝ) (x : Point) :
    quarticNewtonTestObjective σ x =
      (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) +
        (σ / 4) * (quarticNewtonTestQuadraticForm x) ^ (2 : ℕ) := rfl

/-- The case `σ = 1` from the exercise. -/
def quarticNewtonTestSigmaOne : ℝ :=
  1

/-- The case `σ = 10^4` from the exercise. -/
def quarticNewtonTestSigmaTenThousand : ℝ :=
  (10 : ℝ) ^ (4 : ℕ)

/-- The initial point `(cos 70°, sin 70°, cos 70°, sin 70°)`. -/
def quarticNewtonTestInitialPoint70 : Point :=
  !₂[Real.cos (degreesToRadians 70), Real.sin (degreesToRadians 70),
    Real.cos (degreesToRadians 70), Real.sin (degreesToRadians 70)]

/-- The initial point `(cos 50°, sin 50°, cos 50°, sin 50°)`. -/
def quarticNewtonTestInitialPoint50 : Point :=
  !₂[Real.cos (degreesToRadians 50), Real.sin (degreesToRadians 50),
    Real.cos (degreesToRadians 50), Real.sin (degreesToRadians 50)]

end

namespace SunYuan.QuarticRuns

open QuarticBenchmark Filter Topology

theorem same_data :
    quarticNewtonTestMatrix = matrix ∧ quarticNewtonTestInitialPoint70 = initialPoint70 ∧
    quarticNewtonTestInitialPoint50 = initialPoint50 ∧
    quarticNewtonTestSigmaOne = sigmaOne ∧ quarticNewtonTestSigmaTenThousand = sigmaTenThousand :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Both rules work for each of the four initial data sets. The first bound
is global. The second controls the local convergence order. -/
theorem convergence {σ : ℝ} (hσ : 0 ≤ σ) {v : ℕ → Point}
    (hv : ∀ k, v (k+1) = fullStep hσ (v k) ∨ v (k+1) = lineStep hσ (v k)) :
    (∀ k, quarticNewtonTestObjective σ (v k) ≤ (4/5)^k * quarticNewtonTestObjective σ (v 0)) ∧
    (∀ k, ‖v (k+1)‖ ≤ 2*σ*‖operator‖^2*‖v k‖^3) ∧ Tendsto v atTop (𝓝 0) :=
  rate_of_steps hσ hv

/-- Within the unit ball a positive weight also gives a matching lower
bound on the pure Newton error. Thus its order is exactly three away from zero. -/
theorem pure_order {σ : ℝ} (hσ : 0 < σ) {x : Point} (hx : ‖x‖ ≤ 1) :
    2*σ/(1+3*σ*‖operator‖^2) * ‖x‖^3 ≤ ‖fullStep hσ.le x‖ := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm ‖_‖]
  apply (pure_lower hσ.le x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hq := pow_le_pow_left₀ (norm_nonneg _) hx 2
  simpa only [one_pow,mul_one] using
    add_le_add_right (mul_le_mul_of_nonneg_left hq
      (show 0 ≤ 3*σ*‖operator‖^2 by positivity)) 1

end SunYuan.QuarticRuns

namespace SunYuan.TestFunctions.Runs

/-- Endpoint accuracy for the numerical runs of Exercise 3.3.
The method, stopping test and trial steps are recorded by tools/benchmark.py. -/
theorem exercise_3_3_endpoints :
    Near (quartic 1 QuarticBenchmark.initialPoint70) newton_Q1a70_4 ∧
    Near (quartic 1 QuarticBenchmark.initialPoint70) newton_ls_Q1a70_4 ∧
    Near (quartic 1 QuarticBenchmark.initialPoint50) newton_Q1a50_4 ∧
    Near (quartic 1 QuarticBenchmark.initialPoint50) newton_ls_Q1a50_4 ∧
    Near (quartic 10000 QuarticBenchmark.initialPoint70) newton_Q10000a70_4 ∧
    Near (quartic 10000 QuarticBenchmark.initialPoint70) newton_ls_Q10000a70_4 ∧
    Near (quartic 10000 QuarticBenchmark.initialPoint50) newton_Q10000a50_4 ∧
    Near (quartic 10000 QuarticBenchmark.initialPoint50) newton_ls_Q10000a50_4 :=
  ⟨newton_Q1a70_4_near,
   newton_ls_Q1a70_4_near,
   newton_Q1a50_4_near,
   newton_ls_Q1a50_4_near,
   newton_Q10000a70_4_near,
   newton_ls_Q10000a70_4_near,
   newton_Q10000a50_4_near,
   newton_ls_Q10000a50_4_near⟩

end SunYuan.TestFunctions.Runs
