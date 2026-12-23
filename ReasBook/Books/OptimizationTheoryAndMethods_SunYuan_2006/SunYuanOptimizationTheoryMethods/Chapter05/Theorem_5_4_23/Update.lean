/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_5_6
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.HessianBounds
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_17
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_6_extra_2
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import SunYuanOptimizationTheoryMethods.Chapter03.Lemma_3_6_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_3
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Ambient
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open Filter
open Asymptotics
open scoped Matrix.Norms.L2Operator
open RestrictedBroydenAmbient

section Chapter05Theorem5423

variable {n : ℕ}

/-- The Hessian-side restricted-Broyden correction vector
`w = (sᵀ B s)^(1 / 2) • ((sᵀ y)⁻¹ • y - (sᵀ B s)⁻¹ • B s)`. -/
def restrictedBroydenHessianDirection (B : MatrixN n) (s y : Point n) : Point n :=
  Real.sqrt (dotProduct s (B.mulVec s)) •
    ((dotProduct s y)⁻¹ • y -
      (dotProduct s (B.mulVec s))⁻¹ • Matrix.toEuclideanLin B s)

/-- The defining formula for `restrictedBroydenHessianDirection`. -/
theorem restrictedBroydenHessianDirection_eq (B : MatrixN n) (s y : Point n) :
    restrictedBroydenHessianDirection B s y =
      Real.sqrt (dotProduct s (B.mulVec s)) •
        ((dotProduct s y)⁻¹ • y -
          (dotProduct s (B.mulVec s))⁻¹ • Matrix.toEuclideanLin B s) :=
  rfl

/-- The restricted-Broyden Hessian update
`B + (sᵀ y)⁻¹ • y yᵀ - (sᵀ B s)⁻¹ • (B s) (B s)ᵀ + θ • w wᵀ`. -/
def restrictedBroydenHessianUpdate (B : MatrixN n) (s y : Point n) (θ : ℝ) : MatrixN n :=
  B
    + (dotProduct s y)⁻¹ • Matrix.vecMulVec y y
    - (dotProduct s (B.mulVec s))⁻¹ • Matrix.vecMulVec (B.mulVec s) (B.mulVec s)
    + θ •
        Matrix.vecMulVec
          (restrictedBroydenHessianDirection B s y)
          (restrictedBroydenHessianDirection B s y)

/-- The defining formula for `restrictedBroydenHessianUpdate`. -/
theorem restrictedBroydenHessianUpdate_eq (B : MatrixN n) (s y : Point n) (θ : ℝ) :
    restrictedBroydenHessianUpdate B s y θ =
      B
        + (dotProduct s y)⁻¹ • Matrix.vecMulVec y y
        - (dotProduct s (B.mulVec s))⁻¹ • Matrix.vecMulVec (B.mulVec s) (B.mulVec s)
        + θ •
            Matrix.vecMulVec
              (restrictedBroydenHessianDirection B s y)
              (restrictedBroydenHessianDirection B s y) :=
  rfl

/-- Helper for Chapter05 Theorem 5.4.23: tracing the explicit restricted-Broyden Hessian update
isolates the secant-ratio term, the subtractive current quadratic term, and the nonnegative
direction-correction norm. This keeps later packet trace-window arguments on one stable scalar
normal form. -/
theorem restrictedBroydenHessianUpdate_trace_eq_secantRatio_sub_currentQuadratic_add_directionNormSq
    (B : MatrixN n) (s y : Point n) (θ : ℝ) :
    Matrix.trace (restrictedBroydenHessianUpdate B s y θ) =
      Matrix.trace B + ‖y‖ ^ (2 : ℕ) / dotProduct s y -
        ‖Matrix.toEuclideanLin B s‖ ^ (2 : ℕ) /
          dotProduct s (Matrix.toEuclideanLin B s) +
        θ * ‖restrictedBroydenHessianDirection B s y‖ ^ (2 : ℕ) := by
  -- Expand the explicit restricted update once so the trace only sees the three scalar
  -- rank-one contributions.
  rw [restrictedBroydenHessianUpdate_eq]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, div_eq_mul_inv, mul_comm,
    mul_left_comm, mul_assoc]
  ring_nf

/-- Helper for Chapter05 Theorem 5.4.23: the explicit restricted-Broyden Hessian update
satisfies the Hessian-form secant equation `Bₖ₊₁ s = y` whenever its two denominators are
nonzero. -/
theorem restrictedBroydenHessianUpdate_mulVec
    (B : MatrixN n) (s y : Point n) (θ : ℝ)
    (hsy : dotProduct s y ≠ 0)
    (hsBs : dotProduct s (Matrix.toEuclideanLin B s) ≠ 0) :
    (restrictedBroydenHessianUpdate B s y θ).mulVec s = y := by
  have hsTerm :
      (((dotProduct s y)⁻¹ : ℝ) • Matrix.vecMulVec y y).mulVec s = y := by
    ext i
    -- The first rank-one correction maps `s` to `y` because its denominator is `sᵀ y`.
    simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_comm, hsy]
  have hBsTerm :
      (((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ : ℝ) •
          Matrix.vecMulVec (B.mulVec s) (B.mulVec s)).mulVec s =
        B.mulVec s := by
    have hsBs' : s.ofLp ⬝ᵥ B.mulVec s.ofLp ≠ 0 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hsBs
    ext i
    -- The second rank-one term maps `s` back to `B s` because its denominator is `sᵀ B s`.
    calc
      ((((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ : ℝ) •
            Matrix.vecMulVec (B.mulVec s) (B.mulVec s)).mulVec s) i
          = (s.ofLp ⬝ᵥ B.mulVec s.ofLp)⁻¹ * ((s.ofLp ⬝ᵥ B.mulVec s.ofLp) * B.mulVec s.ofLp i) := by
              simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.toEuclideanLin,
                Matrix.toLpLin_apply, dotProduct_comm]
      _ = B.mulVec s.ofLp i := by
            field_simp [hsBs']
  have hOrth :
      dotProduct (restrictedBroydenHessianDirection B s y) s = 0 := by
    -- The correction direction is orthogonal to the secant step, so its outer-product term
    -- vanishes on `s`.
    have hsBs' : s.ofLp ⬝ᵥ B.mulVec s.ofLp ≠ 0 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hsBs
    calc
      dotProduct (restrictedBroydenHessianDirection B s y) s
          = Real.sqrt (s.ofLp ⬝ᵥ B.mulVec s.ofLp) *
              ((s.ofLp ⬝ᵥ y.ofLp) / (s.ofLp ⬝ᵥ y.ofLp) -
                (s.ofLp ⬝ᵥ B.mulVec s.ofLp) / (s.ofLp ⬝ᵥ B.mulVec s.ofLp)) := by
                simp [restrictedBroydenHessianDirection, Matrix.toEuclideanLin,
                  Matrix.toLpLin_apply, dotProduct_sub, dotProduct_smul, dotProduct_comm,
                  div_eq_mul_inv, mul_comm]
      _ = 0 := by
            field_simp [hsy, hsBs']
            ring
  have hDirectionTerm :
      (θ •
          Matrix.vecMulVec
            (restrictedBroydenHessianDirection B s y)
            (restrictedBroydenHessianDirection B s y)).mulVec s =
        0 := by
    have hOrthRight :
        dotProduct s (restrictedBroydenHessianDirection B s y) = 0 := by
      simpa [dotProduct_comm] using hOrth
    ext i
    -- After collapsing the rank-one action, the orthogonality statement kills the scalar
    -- factor.
    simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_comm, hOrthRight]
  calc
    (restrictedBroydenHessianUpdate B s y θ).mulVec s
        = B.mulVec s
            + (((dotProduct s y)⁻¹ : ℝ) • Matrix.vecMulVec y y).mulVec s
            - ((((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ : ℝ) •
                  Matrix.vecMulVec (B.mulVec s) (B.mulVec s)).mulVec s)
            + (θ •
                Matrix.vecMulVec
                  (restrictedBroydenHessianDirection B s y)
                  (restrictedBroydenHessianDirection B s y)).mulVec s := by
              simp [restrictedBroydenHessianUpdate, sub_eq_add_neg, Matrix.add_mulVec,
                Matrix.neg_mulVec]
    _ = B.mulVec s + y - B.mulVec s + 0 := by
          rw [hsTerm, hBsTerm, hDirectionTerm]
    _ = y := by
          abel

end Chapter05Theorem5423
