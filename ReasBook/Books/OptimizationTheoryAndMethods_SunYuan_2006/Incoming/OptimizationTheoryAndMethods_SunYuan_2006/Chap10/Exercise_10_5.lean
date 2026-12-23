/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Lemma_10_3_1
import ReasLib.Optimization.Constraints.InteriorPoint.Reciprocal

open scoped BigOperators

universe u v

/- The bundled problem uses the objective, the constraints, and a nonempty strict feasible
region. Its strict feasible set, barrier sum, and penalty function are derived from those
inputs and the reciprocal barrier. The hypothesis states strict feasibility separately
because `IsMinOn` alone does not assert membership in the minimizing set. -/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Exercise_10_5.lean
Chapter10 Exercise 10.5 (1): if `x σ` solves the reciprocal-barrier subproblem
`min_x f(x) + (1 / σ) * ∑ i, 1 / cᵢ(x)` on the interior region
`{x | ∀ i, 0 < cᵢ(x)}` for every positive `σ`, so in particular each `x σ` lies in that
interior region,
then the achieved penalty value `P(x(σ), σ)` is non-increasing as `σ` increases. -/
#check (@_root_.InteriorPointPenaltyProblem.reciprocalPenaltyValue_antitone :
  ∀ {Point : Type u} {ι : Type v} [Fintype ι]
    (objective : Point → ℝ) (constraint : ι → Point → ℝ) (x : ℝ → Point),
    (∀ {σ : ℝ}, 0 < σ →
      x σ ∈ {y : Point | ∀ i : ι, 0 < constraint i y} ∧
        IsMinOn
          (fun y ↦ objective y + (1 / σ) * ∑ i : ι, 1 / constraint i y)
          {y : Point | ∀ i : ι, 0 < constraint i y}
          (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
    objective (x σ₂) + (1 / σ₂) * ∑ i : ι, 1 / constraint i (x σ₂) ≤
      objective (x σ₁) + (1 / σ₁) * ∑ i : ι, 1 / constraint i (x σ₁))

/- Chapter10 Exercise 10.5 (2): under the same reciprocal-barrier minimizer hypotheses, the
source sum `∑ i, 1 / cᵢ(x(σ))` is non-decreasing as `σ` increases. -/
#check (@_root_.InteriorPointPenaltyProblem.reciprocalBarrierSum_monotone :
  ∀ {Point : Type u} {ι : Type v} [Fintype ι]
    (objective : Point → ℝ) (constraint : ι → Point → ℝ) (x : ℝ → Point),
    (∀ {σ : ℝ}, 0 < σ →
      x σ ∈ {y : Point | ∀ i : ι, 0 < constraint i y} ∧
        IsMinOn
          (fun y ↦ objective y + (1 / σ) * ∑ i : ι, 1 / constraint i y)
          {y : Point | ∀ i : ι, 0 < constraint i y}
          (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
    (∑ i : ι, 1 / constraint i (x σ₁)) ≤
      ∑ i : ι, 1 / constraint i (x σ₂))

/- Chapter10 Exercise 10.5 (3): under the same reciprocal-barrier minimizer hypotheses, the
objective value `f (x(σ))` is non-increasing as `σ` increases. -/
#check (@_root_.InteriorPointPenaltyProblem.reciprocalObjective_antitone :
  ∀ {Point : Type u} {ι : Type v} [Fintype ι]
    (objective : Point → ℝ) (constraint : ι → Point → ℝ) (x : ℝ → Point),
    (∀ {σ : ℝ}, 0 < σ →
      x σ ∈ {y : Point | ∀ i : ι, 0 < constraint i y} ∧
        IsMinOn
          (fun y ↦ objective y + (1 / σ) * ∑ i : ι, 1 / constraint i y)
          {y : Point | ∀ i : ι, 0 < constraint i y}
          (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
    objective (x σ₂) ≤ objective (x σ₁))
