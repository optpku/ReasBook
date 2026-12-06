/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.ENNReal.BigOperators

/-!
# Probability mass functions with prescribed marginal weights

The discrete law `pMFOfSum U w hw` packaged from a finite weight function `w : U → ℝ≥0∞`
normalized by `∑ u, w u = 1`; it is mathlib's `PMF.ofFintype`. This is the reusable primitive
behind Theorem 8.3.3, which uses it to record that a distribution is the source's function `f`.
-/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

/-- The probability mass function determined by a finite, normalized weight function `w`. For a
weight function `w : U → ℝ≥0∞` with `∑ u, w u = 1` on a finite type `U`, `pMFOfSum U w hw` is
mathlib's `PMF.ofFintype` with point masses `w u`; it is the canonical owner of a discrete law
whose masses are given by `w`. -/
noncomputable def pMFOfSum (U : Type u_4) [Fintype U] (w : U → ℝ≥0∞) (hw : ∑ u, w u = 1) :
    PMF U :=
  PMF.ofFintype w hw

/-- The source's normalized weight function `w` is the point mass of `pMFOfSum U w hw` at `u`: the
companion property of `pMFOfSum`. -/
theorem pMFOfSum_apply {U : Type u_4} [Fintype U] (w : U → ℝ≥0∞) (hw : ∑ u, w u = 1)
    (u : U) : pMFOfSum U w hw u = w u := sorry

/-- Marginal-law bridge for a random variable with singleton masses `w`: under
`[IsProbabilityMeasure μ]`, if the weights are the singleton masses of `pMFOfSum U w hw`
(`hparam`) and every singleton event
`X = X ω` has `μ`-mass `w (X ω)`, then the law of `X` is the measure of the mass function
`pMFOfSum U w hw`. -/
theorem hasLaw_pMFOfSum_of_singleton_mass {Ω : Type u_1} {U : Type u_2}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    {X : Ω → U} {w : U → ℝ≥0∞} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmX : Measurable X) (hw : ∑ u, w u = 1)
    (hparam : w = fun u ↦ (pMFOfSum U w hw).toMeasure {u})
    (hmass : ∀ ω, μ (X ⁻¹' {X ω}) = w (X ω)) :
    HasLaw X (pMFOfSum U w hw).toMeasure μ := sorry

end ProbabilityTheory
