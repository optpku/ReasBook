/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.PMFExpectation

/-!
# Definition 8.12.1: expectation and finite expectation of a real random variable

In the countably infinite discrete setting of §8.10.4 the sample space `Ω` carries a probability
distribution `p : PMF Ω`, so `p.toMeasure` is the atomic probability measure with point masses
`P(ω) = p ω`, and a real-valued random variable is a plain function `X : Ω → ℝ`.

The source defines the expected value `E[X]` exactly as in (8.18) but with the sum now an infinite
series, `E[X] := ∑_ω X(ω) P(ω)`, and adds two clauses: `X` is said to have *finite
expectation* (or `E[X]` is finite) when this series converges absolutely (see §A6), and in that case
the defining series converges to the same finite limit no matter how its terms are ordered.

Clause (1) is pure canonical reuse: the series `∑_ω X(ω) P(ω)` is the value of the Bochner integral
`∫ ω, X ω ∂p.toMeasure` by mathlib's discrete expectation-as-series identity `PMF.integral_eq_tsum`,
so no new owner is introduced for `E[X]`. Clause (2) is the reusable Prop-valued predicate
`PMF.HasFiniteExpectation p X` from `Ch8.PMFExpectation`, *defined by* summability of the absolute
weighted series `∑' ω, |X ω| * (p ω).toReal`; summability of the signed weighted series
`∑_ω X(ω) P(ω)` is the companion bridge `hasFiniteExpectation_iff_summable_signed`, and
`hasFiniteExpectation_iff_integrable` bridges the predicate to the canonical finiteness owner
`MeasureTheory.Integrable`. Clause (3) is the reorder-invariance of the value, stated for an
arbitrary reordering `e : Ω ≃ Ω` and driven by `Equiv.tsum_eq` on the signed summable series.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/- Definition 8.12.1 (1). The expected value `E[X] := ∑_ω X(ω) P(ω)` (as in (8.18), now an
infinite series) is the canonical discrete expectation-as-series identity `PMF.integral_eq_tsum`,
reading the Bochner integral `∫ ω, X ω ∂p.toMeasure` as the weighted series
`∑' ω, (p ω).toReal • X ω`; the point mass `P(ω) = p ω` is `PMF.toMeasure_apply_singleton`. -/
#check @PMF.integral_eq_tsum
#check @PMF.toMeasure_apply_singleton

/- Definition 8.12.1 (2). `X` has finite expectation (equivalently, `E[X]` is finite) when the
series is absolutely convergent; `PMF.HasFiniteExpectation` is the reusable owner.
`hasFiniteExpectation_iff_summable_abs` and `summable_abs_weighted` state the absolute convergence
of the series of absolute-value summands `|X ω| * (p ω).toReal` (so the absolute-value series
`∑_ω |X(ω)| P(ω)` is summable), with `toReal_of_pmf_nonneg` supplying the point-mass
nonnegativity `0 ≤ P(ω)`; `hasFiniteExpectation_iff_integrable` bridges to
`MeasureTheory.Integrable`. -/
#check @PMF.HasFiniteExpectation
#check @PMF.hasFiniteExpectation_def
#check @PMF.hasFiniteExpectation_iff_summable_abs
#check @PMF.hasFiniteExpectation_iff_summable_signed
#check @PMF.summable_abs_weighted
#check @PMF.toReal_of_pmf_nonneg
#check @PMF.hasFiniteExpectation_iff_integrable
#check @PMF.expectation_eq_tsum
#check @PMF.expectation_eq_tsum_mul

/- Definition 8.12.1 (3). With finite expectation, the defining series converges to the same
finite limit for any ordering `e : Ω ≃ Ω` of its terms. -/
#check @PMF.expectation_reorder
