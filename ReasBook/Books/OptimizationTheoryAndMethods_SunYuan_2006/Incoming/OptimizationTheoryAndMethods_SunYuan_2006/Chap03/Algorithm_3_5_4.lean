/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_3_2
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_5_2
import ReasLib.Optimization.Algorithms.NegativeCurvatureDirection

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Algorithm_3_5_4.lean
Lean reindexes the book's initialization `k := 1` as `x 0 = x₀`.
Steps 2 and 3 record the gradient, Hessian, and Gill–Murray modified Cholesky
factorization. Steps 4 and 5 record the linear solve or the sign correction of
the direction returned by Algorithm 3.5.2. Steps 6 and 7 record the update and
objective comparison. The pivot and factorization data describe one execution. -/
#check (_root_.NegativeCurvatureDirectionMethodRun :
  (n : ℕ) → (NegativeCurvaturePoint n → ℝ) → Type)

#check (_root_.NegativeCurvaturePoint : ℕ → Type)

#check (@_root_.negativeCurvatureSignCorrection :
  ∀ {n : ℕ}, NegativeCurvaturePoint n → NegativeCurvaturePoint n → NegativeCurvaturePoint n)

#check (@_root_.negativeCurvatureSignCorrection_eq_self_of_inner_nonpos :
  ∀ {n : ℕ} {g d : NegativeCurvaturePoint n}, dotProduct g.ofLp d.ofLp ≤ 0 →
    negativeCurvatureSignCorrection g d = d)

#check (@_root_.negativeCurvatureSignCorrection_eq_neg_of_inner_pos :
  ∀ {n : ℕ} {g d : NegativeCurvaturePoint n}, 0 < dotProduct g.ofLp d.ofLp →
    negativeCurvatureSignCorrection g d = -d)

#check (@_root_.negativeCurvatureSignCorrection_dotProduct_nonpos :
  ∀ {n : ℕ} (g d : NegativeCurvaturePoint n),
    dotProduct g.ofLp (negativeCurvatureSignCorrection g d).ofLp ≤ 0)

#check (@_root_.NegativeCurvatureDirectionStep :
  ∀ {n : ℕ}, ℝ → NegativeCurvaturePoint n → ∀ (L : Matrix (Fin n) (Fin n) ℝ)
    (dDiag eDiag : Fin n → ℝ), NegativeCurvaturePivotStep L dDiag eDiag →
    NegativeCurvaturePoint n → Prop)

#check (@_root_.negativeCurvatureTerminalSmallGradient :
  ∀ {n : ℕ}, ℝ → NegativeCurvaturePoint n → ∀ (L : Matrix (Fin n) (Fin n) ℝ)
    (dDiag eDiag : Fin n → ℝ), NegativeCurvaturePivotStep L dDiag eDiag → Prop)

#check (@_root_.negativeCurvatureTerminalLineSearchFailure :
  ∀ {n : ℕ}, (NegativeCurvaturePoint n → ℝ) → ℝ →
    (ℕ → NegativeCurvaturePoint n) → (ℕ → NegativeCurvaturePoint n) →
    ∀ (L : ℕ → Matrix (Fin n) (Fin n) ℝ) (dDiag eDiag : ℕ → Fin n → ℝ),
    (∀ k : ℕ, NegativeCurvaturePivotStep (L k) (dDiag k) (eDiag k)) →
    (ℕ → NegativeCurvaturePoint n) → (ℕ → ℝ) → ℕ → Prop)

#check (@_root_.NegativeCurvatureDirectionMethodRun.iterates :
  ∀ {n : ℕ} {f : NegativeCurvaturePoint n → ℝ},
    NegativeCurvatureDirectionMethodRun n f → ℕ → NegativeCurvaturePoint n)

#check (@_root_.NegativeCurvatureDirectionMethodRun.iterates_apply :
  ∀ {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) (k : ℕ), A.iterates k = A.x k)

#check (@_root_.NegativeCurvatureDirectionMethodRun.terminatedAt :
  ∀ {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}, NegativeCurvatureDirectionMethodRun n f → ℕ → Prop)

#check (@_root_.NegativeCurvatureDirectionMethodRun.terminatedAt_iff :
  ∀ {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) (k : ℕ),
    A.terminatedAt k ↔
      negativeCurvatureTerminalSmallGradient
          A.ε (A.g k) (A.L k) (A.dDiag k) (A.eDiag k) (A.pivotStep k) ∨
        negativeCurvatureTerminalLineSearchFailure
          f A.ε A.x A.g A.L A.dDiag A.eDiag A.pivotStep A.d A.α k)

#check (@_root_.NegativeCurvatureDirectionMethodRun.step :
  ∀ {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) {k : ℕ}, k < A.terminalIndex →
    NegativeCurvatureDirectionStep
        A.ε (A.g k) (A.L k) (A.dDiag k) (A.eDiag k) (A.pivotStep k) (A.d k) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      f (A.x (k + 1)) < f (A.x k))

#check (@_root_.NegativeCurvatureDirectionMethodRun.terminatedAt_terminalIndex :
  ∀ {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f), A.terminatedAt A.terminalIndex)
