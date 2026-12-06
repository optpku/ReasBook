/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Remark 8.4.1: expectation grouped by the values of `X`

On a finite sample space `Ω` with distribution `p : PMF Ω`, the source starts from the expectation
in (8.18), `E[X] = ∑_ω X(ω) P(ω)`, groups the terms according to the value `s = X(ω)`, and reads
off (8.19): `E[X] = ∑_{s ∈ S} s · P[X = s]`, where `S` is the image of `X`.

The expectation `E[X]` is the Bochner integral `∫ ω, X ω ∂p.toMeasure`, matching the chapter's
convention for real-valued random variables; the image `S` is written as the concrete finset
`(Set.univ.image X).toFinset`; and `P[X = s]` is the point mass `(p.map X) s` of the law of `X`,
which equals the event mass `p.toMeasure (rvEvent X s)` by
`ProbabilityTheory.PMF.toMeasure_rvEvent_eq_map_apply`.

Finite sample spaces need no integrability hypothesis, and no new definition, class or structure is
introduced: (8.19) is a regrouping of mathlib's finite expectation formula `PMF.integral_eq_sum`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Remark 8.4.1, equation (8.19): if `S` is the image of the random variable `X : Ω → ℝ`, grouping
the terms of the expectation `E[X] = ∫ ω, X ω ∂p.toMeasure` of (8.18) by the value `s = X(ω)`
identifies the contribution of each `s ∈ S` with `s * P[X = s]`, so
`E[X] = ∑_{s ∈ S} s * P[X = s]`. Here `S` is the concrete finset `(Set.univ.image X).toFinset`
and `P[X = s]` is the point mass `(p.map X) s` of the law of `X`, whose fiber form
`∑ ω, if s = X ω then p ω else 0` is given by `map_apply_singleton_eq_fiber_sum`. -/
theorem expectation_eq_sum_image (p : PMF Ω) (X : Ω → ℝ) :
    ∫ ω, X ω ∂p.toMeasure
      = ∑ s ∈ (Set.univ.image X).toFinset, s * ((p.map X) s).toReal := sorry

/-- Convention bridge for Remark 8.4.1: on a finite sample space, the image-indexed sum of (8.19) is
the regrouping of the sample-space expectation series `∑_ω X(ω) P(ω)` of (8.18), here
`∑ ω : Ω, X ω * (p ω).toReal`, i.e. mathlib's `PMF.integral_eq_sum`. -/
theorem expectation_eq_sum_fiberwise (p : PMF Ω) (X : Ω → ℝ) :
    ∫ ω, X ω ∂p.toMeasure = ∑ ω : Ω, X ω * (p ω).toReal := sorry

/- Canonical owners reused by Remark 8.4.1: the finite expectation formula, the point mass of the
law `p.map X`, and the chapter's finite fiber sum for that mass. -/
#check @PMF.integral_eq_sum
#check @PMF.map_apply
#check @map_apply_singleton_eq_fiber_sum

end PMF

end ProbabilityTheory
