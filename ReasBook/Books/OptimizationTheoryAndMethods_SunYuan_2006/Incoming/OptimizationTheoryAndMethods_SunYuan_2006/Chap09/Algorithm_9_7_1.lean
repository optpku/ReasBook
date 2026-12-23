/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LinearProgramming.InteriorPoint

open LinearProgramming

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Algorithm_9_7_1.lean
A primal-dual interior-point run starts in the strictly feasible set for the linear data
`(A, b, c)`. At iteration `k`, the Newton direction solves the block system with homogeneous
affine blocks and complementarity right-hand side `-Xᵏ Sᵏ e + σ_k μ_k e`, where
`σ_k ∈ [0, 1]` and `μ_k = (xᵏ)ᵀ sᵏ / n`. The next state adds `α_k` times that direction
to the current state, and its primal and slack coordinates are strictly positive.
-/
#check (_root_.LinearProgramming.PrimalDualRun.spec :
    ∀ {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)}
    (F : PrimalDualRun A b c),
    F.state 0 ∈ strictlyFeasibleSet A b c ∧
      (∀ k : ℕ, F.sigma k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : ℕ, F.mu k = (F.state k).complementarityAverage) ∧
      (∀ k : ℕ, SolvesPrimalDualNewtonSystem A (F.state k) (F.sigma k) (F.direction k)) ∧
      (∀ k : ℕ, F.state (k + 1) = (F.state k).updated (F.alpha k) (F.direction k)) ∧
      (∀ k : ℕ,
        EuclideanSpace.IsStrictlyPositive (F.state (k + 1)).x ∧
          EuclideanSpace.IsStrictlyPositive (F.state (k + 1)).s))

#check (_root_.LinearProgramming.PrimalDualRun :
  ∀ {n m : ℕ}, Matrix (Fin m) (Fin n) ℝ →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → Type)

#check (_root_.LinearProgramming.PrimalDualRun.stateSequence_apply :
  ∀ {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} (F : PrimalDualRun A b c) (k : ℕ),
    F.stateSequence k = F.state k)
