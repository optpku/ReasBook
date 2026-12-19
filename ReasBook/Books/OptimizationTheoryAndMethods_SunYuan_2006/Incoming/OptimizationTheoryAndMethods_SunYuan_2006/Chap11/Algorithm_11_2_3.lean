/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.EqualityConstrained.GeneralizedEliminationRun

open scoped Gradient

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Algorithm_11_2_3.lean
Chapter 11, Algorithm 11.2.3, the general elimination method.

The data are a fixed ambient objective `f`, equality constraint `c`, feasible set `X`,
nonnegative tolerance `ε`, and initial Step 2 data `(M₁, (w₁)_N, λ₁)`. The indexed
families are the elimination maps `M_k`, nonbasic variables `(w_k)_N`, multipliers
`λ_k`, directions `d̄_k`, and step sizes `α_k`. The ambient points have dimension `n`,
the basic and constraint points have dimension `m`, and the nonbasic points have
dimension `n - m`. The current iterate is
`x_k = S_B φ̄_k ((w_k)_N) + S_N (w_k)_N`.

Step 2 uses the active-stage conditions and computes the reduced gradient `ḡ_k` by
formulas (11.2.32)–(11.2.33). Step 3 stops when `‖ḡ_k‖ ≤ ε`. Step 4 uses a feasible
descent direction and exact reduced-space line search over positive feasible
parameters. The reduced feasible set is the pullback of `X` along the current
elimination graph. The next stage realizes the trial point
`S_B φ̄_k ((w_k)_N + α_k d̄_k) + S_N ((w_k)_N + α_k d̄_k)`.
-/
#check (_root_.EqualityConstrained.GeneralizedEliminationRun : ℕ → ℕ → Type)

#check (_root_.EqualityConstrained.GeneralizedEliminationStageValid :
  ∀ {n m : ℕ},
    (EuclideanSpace ℝ (Fin n) → ℝ) → Set (EuclideanSpace ℝ (Fin n)) →
    EqualityConstrained.GeneralizedEliminationMethod n m →
    EuclideanSpace ℝ (Fin (n - m)) → EuclideanSpace ℝ (Fin m) → Prop)

#check (_root_.EqualityConstrained.GeneralizedEliminationRun.stage_valid :
  ∀ {n m : ℕ} (run : EqualityConstrained.GeneralizedEliminationRun n m)
    {k : ℕ}, 1 ≤ k → run.active k →
    EqualityConstrained.GeneralizedEliminationStageValid
      run.objective run.feasibleSet (run.elimination k) (run.reducedVariable k) (run.multiplier k))

#check (_root_.EqualityConstrained.GeneralizedEliminationRun.iterateSequence_apply :
  ∀ {n m : ℕ} (run : EqualityConstrained.GeneralizedEliminationRun n m) (k : ℕ),
    run.iterateSequence k = run.iterate k)

#check (_root_.EqualityConstrained.GeneralizedEliminationRun.currentReducedGradient_eq_nonbasicResidual :
  ∀ {n m : ℕ} (run : EqualityConstrained.GeneralizedEliminationRun n m)
    {k : ℕ}, 1 ≤ k → run.active k →
    run.currentReducedGradient k =
      Matrix.toEuclideanLin
        ((run.elimination k).nonbasicBlock.transpose : Matrix (Fin (n - m)) (Fin n) ℝ)
        (gradient run.objective (run.iterate k) -
          Matrix.toEuclideanLin
            ((EqualityConstrained.constraintJacobian run.constraint (run.iterate k)).transpose :
              Matrix (Fin n) (Fin m) ℝ)
            (run.multiplier k)))

#check (_root_.EqualityConstrained.GeneralizedEliminationRun.stepSize_isMinOn_of_active_succ :
  ∀ {n m : ℕ} (run : EqualityConstrained.GeneralizedEliminationRun n m)
    {k : ℕ}, 1 ≤ k → run.active (k + 1) →
    IsMinOn
      (fun a : ℝ ↦
        (run.elimination k).reducedObjective run.objective
          (run.reducedVariable k + a • run.direction k))
      (run.stageLineSearchDomain k)
      (run.stepSize k))

#check (_root_.EqualityConstrained.GeneralizedEliminationRun.iterate_succ_eq_trialPoint :
  ∀ {n m : ℕ} (run : EqualityConstrained.GeneralizedEliminationRun n m)
    {k : ℕ}, 1 ≤ k → run.active (k + 1) →
    run.iterate (k + 1) = run.trialPoint k)
