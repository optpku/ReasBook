/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_3_extra_1
import ReasLib.Optimization.InteriorPoint.InexactLogBarrier

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Algorithm_10_3_5.lean
Algorithm 10.3.5 specifies the inexact log-barrier function method.
The initial iterate condition (10.3.15) is strict feasibility for `cᵢ(x) ≥ 0`
and is recorded in `InexactLogBarrier.initialState_strictFeasible`.
The multiplier `λᵢ = 1 / (σ * cᵢ(x))`, Newton matrix, residual, and negative
inverse-matrix direction in (10.3.42) are given by `LogBarrier.multiplier`,
`LogBarrier.newtonMatrix`, `LogBarrier.newtonResidual`, and `LogBarrier.direction`.

Step 2 uses the explicit initial state, checks the objective gradient norm for a
zero direction, and on continuation recomputes at the same iterate and stage with
`σ := 10 * σ`. Step 3 uses the full step in the strict interior or nine tenths of
the greatest weakly feasible boundary steplength in `(0, 1]`. Step 4 updates
`x` to `x + α • d`, applies the scaled barrier-budget test of Algorithm 10.3.3
at this point with the old `σ`, and on continuation uses the new iterate and
tenfold penalty parameter. Both moving branches advance the stage index.
The strict feasible set and barrier sum are those of `InteriorPointPenaltyProblem`,
as used in Algorithm 10.3.3 and Theorem 10.3.4.
-/
#check (_root_.InexactLogBarrier : ℕ → ℕ → Type)

#check (@_root_.InexactLogBarrier.Transition :
  ∀ {n m : ℕ}, InexactLogBarrier n m → ℕ → InexactLogBarrier.StageState n m →
    ℕ → InexactLogBarrier.TransitionResult n m → Prop)

#check (@_root_.InexactLogBarrier.StepSizeCase :
  ∀ {n m : ℕ}, (Fin m → EuclideanSpace ℝ (Fin n) → ℝ) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Prop)

#check (@_root_.InexactLogBarrier.initialState :
  ∀ {n m : ℕ}, InexactLogBarrier n m → InexactLogBarrier.StageState n m)
