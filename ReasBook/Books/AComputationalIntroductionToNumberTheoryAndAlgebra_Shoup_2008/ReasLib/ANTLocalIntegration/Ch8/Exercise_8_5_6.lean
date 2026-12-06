/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_5_6_Experiment
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Order.Basic

/-!
# Exercise 8.5.6 (source Exercise 8.35): `7` is the likely winner

One rolls a pair of dice, records the value of the sum, and repeats this until some value `ℓ` has
been recorded `n` times; `ℓ` is declared the winner. The rolls of the dice are mutually
independent, and `α_n` is the probability that `7` does not win. The source asks for a careful
argument that `α_n → 0` as `n → ∞`.

The winning event uses the first time any sum reaches multiplicity `n`, with its
finite pigeonhole horizon. Each roll has the fair pair law and the observed sums are mutually
independent. The sum `7` is the unique most probable value of the single-roll sum law.

This file keeps the source's wording and states the labelled asymptotic in `α_n` form.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

@[expose] public section

namespace Dice

/-- Exercise 8.5.6: in the repeated two-dice game, under mutual independence of the successive
rolls and with every roll a uniformly random pair of fair dice, the probability `α_n` that `7`
does not win tends to `0` as the stopping parameter `n` tends to infinity. -/
theorem alpha_seven_tendsto {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {roll : ℕ → Ω → Space}
    (hlaw : ∀ k, @HasLaw Ω Space _ _ (roll k) (PMF.uniformOfFintype Space).toMeasure μ)
    (hindep : iIndepFun (fun k ω ↦ sumValue (roll k ω)) μ) :
    Filter.Tendsto (fun n ↦ alpha μ roll n) Filter.atTop (nhds 0) := sorry

end Dice
