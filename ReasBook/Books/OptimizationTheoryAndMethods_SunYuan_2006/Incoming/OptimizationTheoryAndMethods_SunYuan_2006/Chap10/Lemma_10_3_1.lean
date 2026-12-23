/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_3_extra_1
import ReasLib.Optimization.Constraints.InteriorPoint

universe u v

-- Semantic recall: `IsMinOn` is the canonical mathlib minimizer API, and
-- `Definition_10_3_extra_1` now owns the strict-feasible and penalty-function surfaces.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Lemma_10_3_1.lean
Chapter10 Lemma 10.3.1 (1): if `x σ` minimizes the Chapter 10 interior-point penalty
subproblem for every `σ > 0`, then `problem.objective (x σ)` is antitone in the barrier
parameter, so `problem.objective (x σ₂) ≤ problem.objective (x σ₁)` whenever
`0 < σ₁ < σ₂`. -/
#check (@_root_.InteriorPointPenaltyProblem.objective_antitone :
  ∀ {Point : Type u} {ι : Type v} [Fintype ι]
    (problem : InteriorPointPenaltyProblem Point ι) (x : ℝ → Point),
    (∀ {σ : ℝ}, 0 < σ →
      x σ ∈ problem.strictFeasibleSet ∧
        IsMinOn (problem.penaltyFunction σ) problem.strictFeasibleSet (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
    problem.objective (x σ₂) ≤ problem.objective (x σ₁))

/- Chapter10 Lemma 10.3.1 (2): under the same interior-point penalty minimizer hypotheses, the
source barrier sum `problem.barrierSum (x σ)` is monotone in the opposite direction, so
`problem.barrierSum (x σ₂) ≥ problem.barrierSum (x σ₁)` whenever `0 < σ₁ < σ₂`. -/
#check (@_root_.InteriorPointPenaltyProblem.barrierSum_monotone :
  ∀ {Point : Type u} {ι : Type v} [Fintype ι]
    (problem : InteriorPointPenaltyProblem Point ι) (x : ℝ → Point),
    (∀ {σ : ℝ}, 0 < σ →
      x σ ∈ problem.strictFeasibleSet ∧
        IsMinOn (problem.penaltyFunction σ) problem.strictFeasibleSet (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
    problem.barrierSum (x σ₂) ≥ problem.barrierSum (x σ₁))

/- If the barrier stays positive on the positive half-line and `x σ` minimizes the Chapter 10
interior-point penalty subproblem for every `σ > 0`, then the attained penalty value
`problem.penaltyFunction σ (x σ)` is antitone in the barrier parameter. -/
#check (@_root_.InteriorPointPenaltyProblem.penaltyValue_antitone :
  ∀ {Point : Type u} {ι : Type v} [Fintype ι]
    (problem : InteriorPointPenaltyProblem Point ι) (x : ℝ → Point),
    problem.HasPositiveBarrierValues →
    (∀ {σ : ℝ}, 0 < σ →
      x σ ∈ problem.strictFeasibleSet ∧
        IsMinOn (problem.penaltyFunction σ) problem.strictFeasibleSet (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
    problem.penaltyFunction σ₂ (x σ₂) ≤ problem.penaltyFunction σ₁ (x σ₁))
