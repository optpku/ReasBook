/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_6_1

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

section

variable {m n : ℕ}


private abbrev Jacobian (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ
private abbrev HessianApproximation (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The Powell-Yuan projector `P̄ = I - A A⁺` from `(13.6.17)`. -/
def powellYuanProjector
    (A : Jacobian n m) : HessianApproximation n :=
  (1 : HessianApproximation n) - A * A⁺

scoped[PowellYuan1364] notation:max "P̄[" A "]" => powellYuanProjector A

open scoped PowellYuan1364

/-- Unfolding `P̄[A]` gives the source formula `P̄ = I - A A⁺`. -/
theorem powellYuanProjector_eq
    (A : Jacobian n m) :
    P̄[A] = (1 : HessianApproximation n) - A * A⁺ := rfl

/-- The shifted gradient `ḡ_k = g_k + B_k d̂_k` from `(13.6.18)`. -/
def powellYuanBarGradient
    (g : Point n) (B : HessianApproximation n) (A : Jacobian n m) (d : Point n) : Point n :=
  g + Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d)

scoped[PowellYuan1364] notation:max "ḡ[" g ", " B ", " A ", " d "]" =>
  powellYuanBarGradient g B A d

/-- Unfolding `ḡ[g, B, A, d]` gives the source formula
`ḡ_k = g_k + B_k d̂_k`. -/
theorem powellYuanBarGradient_eq
    (g : Point n) (B : HessianApproximation n) (A : Jacobian n m) (d : Point n) :
    ḡ[g, B, A, d] =
      g + Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d) := rfl

/-- The source current multiplier `λ_k = A_k⁺ ḡ_k` attached to the shifted gradient
`ḡ_k`. -/
def powellYuanStageMultiplier
    (g : Point n) (B : HessianApproximation n) (A : Jacobian n m) (d : Point n) :
    EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin A⁺ (ḡ[g, B, A, d])

/-- Unfolding `powellYuanStageMultiplier g B A d` gives the source formula
`λ_k = A_k⁺ ḡ_k`. -/
theorem powellYuanStageMultiplier_eq
    (g : Point n) (B : HessianApproximation n) (A : Jacobian n m) (d : Point n) :
    powellYuanStageMultiplier g B A d =
      Matrix.toEuclideanLin A⁺ (ḡ[g, B, A, d]) := rfl

/-- The projected shifted gradient `P̄_k ḡ_k` appearing in Lemma 13.6.4. -/
def powellYuanProjectedBarGradient
    (g : Point n) (B : HessianApproximation n) (A : Jacobian n m) (d : Point n) : Point n :=
  Matrix.toEuclideanLin (P̄[A]) (ḡ[g, B, A, d])

scoped[PowellYuan1364] notation:max "P̄ḡ[" g ", " B ", " A ", " d "]" =>
  powellYuanProjectedBarGradient g B A d

/-- Unfolding `P̄ḡ[g, B, A, d]` gives the source quantity `P̄_k ḡ_k`. -/
theorem powellYuanProjectedBarGradient_eq
    (g : Point n) (B : HessianApproximation n) (A : Jacobian n m) (d : Point n) :
    P̄ḡ[g, B, A, d] =
      Matrix.toEuclideanLin (P̄[A]) (ḡ[g, B, A, d]) := rfl

/-- The reduced trust-region radius `Δ̄_k = sqrt (Δ_k^2 - ‖d̂_k‖₂^2)` from `(13.6.20)`. -/
def powellYuanReducedTrustRegionRadius
    (Δ : ℝ) (A : Jacobian n m) (d : Point n) : ℝ :=
  Real.sqrt (Δ ^ (2 : ℕ) - ‖powellYuanHatDirection (P̄[A]) d‖ ^ (2 : ℕ))

scoped[PowellYuan1364] notation:max "Δ̄[" Δ ", " A ", " d "]" =>
  powellYuanReducedTrustRegionRadius Δ A d

/-- Unfolding `Δ̄[Δ, A, d]` gives the source formula
`Δ̄_k = sqrt (Δ_k^2 - ‖d̂_k‖₂^2)`. -/
theorem powellYuanReducedTrustRegionRadius_eq
    (Δ : ℝ) (A : Jacobian n m) (d : Point n) :
    Δ̄[Δ, A, d] =
      Real.sqrt
        (Δ ^ (2 : ℕ) - ‖powellYuanHatDirection (P̄[A]) d‖ ^ (2 : ℕ)) := rfl

end
