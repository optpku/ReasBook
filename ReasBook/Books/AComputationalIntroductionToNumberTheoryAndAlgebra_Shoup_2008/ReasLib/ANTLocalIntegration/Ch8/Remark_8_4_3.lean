/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Map
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable

/-!
# Remark 8.4.3: expectation of a function of an arbitrary random variable

In §8.4 "Expectation and variance" the source defines the expectation of a real-valued random
variable by the sum `E[X] = ∑_ω X(ω) P(ω)` (equation (8.18)). Grouping the terms with `X(ω) = s`
over the image `S` of `X` gives equation (8.19) `E[X] = ∑_{s∈S} s · P[X = s]`, and
Remark 8.4.3 generalizes this to an *arbitrary* random variable `X : Ω → S` (not necessarily
real-valued) together with a real-valued function `f : S → ℝ` on its image, yielding equation (8.20)

  `E[f(X)] = ∑_{s∈S} f(s) · P[X = s]`.

Since `Ω` is finite, the image `S` of `X` is the finite set `Set.univ.image X` of values of `X`,
written as the concrete finset `(Set.univ.image X).toFinset`; the sum of (8.20) therefore runs over
exactly the image of `X`, and the ambient codomain of `X` need not be finite. Because `Ω` is finite
the image is finite, so the sum is finite; the theorem takes the resulting
`Fintype (Set.univ.image X : Set S)` instance as an explicit bracket argument rather than assuming
`S` itself is finite, and neither `S` nor `f` needs any measurability hypothesis.

Following the section convention (see `Ch8/Remark_8_4_4.lean` and `Ch8/Remark_8_12_2.lean`), the
distribution on `Ω` is a probability mass function `p : PMF Ω` with atomic measure `p.toMeasure`
(point masses `P(ω) = p ω`), a random variable is a plain function `X : Ω → S`, the law of `X` is
the pushforward `p.map X`, the mass `P[X = s]` is `((p.map X) s).toReal`, and the expectation
`E[f(X)]` is the Chapter 8 owner `PMF.expectation` (Definition 8.4.1), which agrees with the
Bochner integral `∫ ω, f (X ω) ∂p.toMeasure`. The rearrangement identity is the pushforward change
of variables `MeasureTheory.integral_map` read in finite-sum form `PMF.integral_eq_sum` with the
mass `PMF.map_apply`.

Remark 8.4.3 is the finite sibling of Remark 8.12.2 (3) (`expectation_comp_eq_tsum_image`), which
states (8.20) in the countably-infinite `∑'` presentation. The more general canonical owners are
exposed only for reuse in the trailing `#check` block rather than re-declared.
-/

universe u v

open MeasureTheory ProbabilityTheory
open scoped BigOperators

public section

namespace ProbabilityTheory

/-- Remark 8.4.3. Equation (8.20). Let `X : Ω → S` be an arbitrary random variable (not
necessarily real-valued) on a finite sample space with probability mass function `p : PMF Ω`, where
`S` is the ambient codomain of the values of `X`; the book's set `S`, the image of `X`, is the
subset `Set.univ.image X`. For a real-valued `f : S → ℝ`, grouping the terms `f(X(ω)) P(ω)` of the
defining sum (8.18) with `X(ω) = s` gives
`PMF.expectation p (fun ω ↦ f (X ω)) = ∑ s ∈ (Set.univ.image X).toFinset,
f s * ((p.map X) s).toReal`, where the sum runs over exactly the image of `X` (so the book's
`∑_{s∈S}` is `∑_{s ∈ Set.univ.image X}`), the law of `X` is the pushforward `p.map X`, and
`(p.map X) s = P[X = s]` is zero for `s` outside the image. -/
theorem expectation_comp_eq_sum_image {Ω : Type u} {S : Type v} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → S) (f : S → ℝ) [Fintype (Set.univ.image X : Set S)] :
    PMF.expectation p (fun ω ↦ f (X ω))
      = ∑ s ∈ (Set.univ.image X).toFinset, f s * ((p.map X) s).toReal := sorry

/-- Bridge from the pushforward reading of equation (8.20) to the source's registered-event
vocabulary: for measurable codomain `S` whose singletons are measurable, the mass
`(p.map X) s` of the law of `X` is the measure `p.toMeasure (rvEvent X s)` of the event `X = s`.
The measurability on `S` is local to the event term; the main identity does not depend on it. -/
theorem map_apply_toReal_eq_rvEvent {Ω : Type u} {S : Type v}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace S] (p : PMF Ω) (X : Ω → S) (s : S) :
    ((p.map X) s).toReal = (p.toMeasure (rvEvent X s)).toReal := sorry

end ProbabilityTheory

end

-- Remark 8.4.3 canonical reuse: equation (8.20) is the finite change-of-variables
-- `MeasureTheory.integral_map` (pushforward: `∫ y, f y ∂(p.map X).toMeasure` equals
-- `∫ ω, f (X ω) ∂p.toMeasure`) together with `PMF.expectation_eq_integral`
-- (`PMF.expectation p g = ∫ ω, g ω ∂p.toMeasure`) and `PMF.integral_eq_sum`
-- (`∫ a, g a ∂p.toMeasure = ∑ a, (p a).toReal • g a`); the mass `P[X = s]` is `PMF.map_apply`
-- (`(p.map X) s = ∑' ω, if s = X ω then p ω else 0`). These owners are more general or
-- differently layered than the source, so they are exposed here only for reuse. The event
-- mass `P[X = s] = p.toMeasure (rvEvent X s)` equals the atom `(p.map X) s` by
-- `ProbabilityTheory.toMeasure_rvEvent_eq_map_apply`.
#check @MeasureTheory.integral_map
#check @PMF.expectation_eq_integral
#check @PMF.integral_eq_sum
#check @PMF.map_apply
#check @ProbabilityTheory.toMeasure_rvEvent_eq_map_apply
