/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.PreconditionedConjugateGradient

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap04/Algorithm_4_2_extra_3.lean
Chapter 04, Algorithm 4.2-extra-3 specifies preconditioned conjugate gradients for
`G.mulVec x + b = 0` with initial point `x0` and invertible preconditioner `W`.
The preconditioned residual is `v k = (W⁻¹).mulVec (r k)` at every stage.
The step-size and recurrence quotients and successor updates apply at stages with
`r k ≠ 0`. A zero residual gives zero subsequent residuals and directions and a
stationary iterate sequence. The textbook gradient `g k` is the residual `r k`.
-/
#check (_root_.PCG.Run :
  {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
    (Fin n → ℝ) → (Fin n → ℝ) → Type)

#check (_root_.PCG.Run.iterates :
  {n : ℕ} → {G W : Matrix (Fin n) (Fin n) ℝ} → {b x0 : Fin n → ℝ} →
    PCG.Run G W b x0 → ℕ → Fin n → ℝ)

#check (_root_.PCG.Run.terminatedAt :
  {n : ℕ} → {G W : Matrix (Fin n) (Fin n) ℝ} → {b x0 : Fin n → ℝ} →
    PCG.Run G W b x0 → ℕ → Prop)

#check (_root_.PCG.Run.g :
  {n : ℕ} → {G W : Matrix (Fin n) (Fin n) ℝ} → {b x0 : Fin n → ℝ} →
    PCG.Run G W b x0 → ℕ → Fin n → ℝ)

#check (_root_.PCG.Run.terminatedAt_mono :
  {n : ℕ} → {G W : Matrix (Fin n) (Fin n) ℝ} → {b x0 : Fin n → ℝ} →
    (A : PCG.Run G W b x0) → {k t : ℕ} →
    A.terminatedAt k → k ≤ t → A.terminatedAt t)

#check (_root_.PCG.Run.g_eq_zero_of_terminatedAt :
  {n : ℕ} → {G W : Matrix (Fin n) (Fin n) ℝ} → {b x0 : Fin n → ℝ} →
    (A : PCG.Run G W b x0) → {k t : ℕ} →
    A.terminatedAt k → k ≤ t → A.g t = 0)

#check (_root_.PCG.Run.v_eq_zero_of_terminatedAt :
  {n : ℕ} → {G W : Matrix (Fin n) (Fin n) ℝ} → {b x0 : Fin n → ℝ} →
    (A : PCG.Run G W b x0) → {k t : ℕ} →
    A.terminatedAt k → k ≤ t → A.v t = 0)

#check (_root_.PCG.Run.d_eq_zero_of_terminatedAt :
  {n : ℕ} → {G W : Matrix (Fin n) (Fin n) ℝ} → {b x0 : Fin n → ℝ} →
    (A : PCG.Run G W b x0) → {k t : ℕ} →
    A.terminatedAt k → k ≤ t → A.d t = 0)

#check (_root_.PCG.Run.x_eq_of_terminatedAt :
  {n : ℕ} → {G W : Matrix (Fin n) (Fin n) ℝ} → {b x0 : Fin n → ℝ} →
    (A : PCG.Run G W b x0) → {k t : ℕ} →
    A.terminatedAt k → k ≤ t → A.x t = A.x k)

#check (_root_.PCG.Run.nonterminalStep :
  {n : ℕ} → {G W : Matrix (Fin n) (Fin n) ℝ} → {b x0 : Fin n → ℝ} →
    (A : PCG.Run G W b x0) → {k : ℕ} → A.r k ≠ 0 →
    dotProduct (A.d k) (G.mulVec (A.d k)) ≠ 0 ∧
      A.α k = dotProduct (A.r k) (A.v k) / dotProduct (A.d k) (G.mulVec (A.d k)) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      A.r (k + 1) = A.r k + A.α k • G.mulVec (A.d k) ∧
      dotProduct (A.r k) (A.v k) ≠ 0 ∧
      A.β k = dotProduct (A.r (k + 1)) (A.v (k + 1)) / dotProduct (A.r k) (A.v k) ∧
      A.d (k + 1) = -A.v (k + 1) + A.β k • A.d k)
