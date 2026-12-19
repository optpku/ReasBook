/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_1

open Matrix

noncomputable section

section

variable {m n : ℕ}

/-- The explicit multiplier-dependent step `d(λ, μ)` from `(13.5.20)`, viewed on the Euclidean
step space. -/
def cdtMultiplierStep
    (B : MatrixN n) (g : StepVector n) (A : JacobianMatrix n m) (c : ConstraintVector m)
    (lambdaStar muStar : ℝ) : StepVector n :=
  -Matrix.toEuclideanLin
      (cdtShiftedHessian B A lambdaStar muStar)⁻¹
      (g + muStar • Matrix.toEuclideanLin A c)

/-- The four source multiplier/activity alternatives in Lemma 13.5.4, expressed with the Euclidean
`ℓ2` norms on the step and residual spaces. -/
def IsCdtMultiplierCase
    (A : JacobianMatrix n m) (c : ConstraintVector m) (Δ ξ : ℝ)
    (d : StepVector n) (lambdaStar muStar : ℝ) : Prop :=
  (lambdaStar = 0 ∧ muStar = 0) ∨
    (0 < lambdaStar ∧ muStar = 0 ∧ ‖d‖ = Δ) ∨
    (lambdaStar = 0 ∧ 0 < muStar ∧ ‖cdtConstraintResidual c A d‖ = ξ) ∨
    (0 < lambdaStar ∧ 0 < muStar ∧ ‖d‖ = Δ ∧ ‖cdtConstraintResidual c A d‖ = ξ)

end
