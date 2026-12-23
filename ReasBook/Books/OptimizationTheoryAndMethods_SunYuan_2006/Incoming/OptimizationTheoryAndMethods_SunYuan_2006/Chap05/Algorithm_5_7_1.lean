/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LBFGS

open scoped InnerProductSpace

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Algorithm_5_7_1.lean
Chapter 5, Algorithm 5.7.1 computes `Hₖ gₖ` with the L-BFGS two-loop recursion on the
stored pairs from `(s_{k-m}, y_{k-m})` through `(s_{k-1}, y_{k-1})`. The initial
Euclidean matrix `Hₖ⁽⁰⁾` acts through `Matrix.toEuclideanLin`.
-/
#check (@_root_.LBFGS.twoLoop :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E →ₗ[ℝ] E) → E → List (LBFGS.CorrectionPair E) → E)

#check (@_root_.LBFGS.rho :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], E → E → ℝ)

#check (_root_.LBFGS.CorrectionPair : Type u → Type u)

#check (@_root_.LBFGS.CorrectionPair.rho :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], LBFGS.CorrectionPair E → ℝ)

#check (@_root_.LBFGS.backwardLoop :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    E → List (LBFGS.CorrectionPair E) → E × List ℝ)

#check (@_root_.LBFGS.forwardLoop :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    E → List (LBFGS.CorrectionPair E) → List ℝ → E)

#check (@_root_.LBFGS.twoLoop_singleton :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Hk0 : E →ₗ[ℝ] E) (gk : E) (entry : LBFGS.CorrectionPair E),
    LBFGS.twoLoop Hk0 gk [entry] =
      let α := entry.rho * ⟪entry.s, gk⟫_ℝ
      let q := gk - α • entry.y
      let r := Hk0 q
      let β := entry.rho * ⟪entry.y, r⟫_ℝ
      r + (α - β) • entry.s)

#check (@_root_.LBFGS.rho_eq_dotProduct :
  ∀ {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)), LBFGS.rho s y = (dotProduct s y)⁻¹)
