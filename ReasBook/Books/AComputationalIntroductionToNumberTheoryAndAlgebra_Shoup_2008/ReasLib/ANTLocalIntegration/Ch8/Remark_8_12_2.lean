/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Assumption_8_12_1_ExtendedExpectation

/-!
# Remark 8.12.2: regrouping the terms of the expectation series

In the countably-infinite discrete setting of §8.10.4 the sample space `Ω` carries a probability
distribution `p` (`p : PMF Ω`, so `p.toMeasure` is the atomic probability measure with point masses
`P(ω) = p ω`), and a real-valued random variable is a plain function `X : Ω → ℝ` whose expectation
is the Bochner integral `E[X] = ∫ ω, X ω ∂p.toMeasure`.

The source remark states that when `E[X]` exists the terms of the series `∑_ω X(ω) P(ω)` may be
regrouped without changing its value; concretely, grouping the terms over the level sets
`X ⁻¹' {s}` of the image `S` of `X` gives equation (8.19) `E[X] = ∑_{s∈S} s · P[X = s]`, and the
same regrouping for a real-valued `f` gives equation (8.20) `E[f(X)] = ∑_{s∈S} f(s) · P[X = s]`.
The image `S` is recovered as the support of the pushforward law `p.map X`, whose value
`(p.map X) s = P[X = s]` is the probability that `X` takes the value `s`; the side condition
"`E[X]` exists" / "`E[f(X)]` exists" is rendered as the integrability hypothesis
`Integrable X p.toMeasure` / `Integrable (fun ω ↦ f (X ω)) p.toMeasure`.

The canonical owners of the underlying manipulations are mathlib's series-regrouping
(`ENNReal.tsum_fiberwise`, `HasSum.prod_fiberwise`), measure change (`MeasureTheory.integral_map`,
`MeasureTheory.lintegral_map`), the discrete expectation-as-series identity (`PMF.integral_eq_tsum`)
and the singleton mass / pushforward API (`PMF.toMeasure_apply_singleton`,
`PMF.map_apply`); they are exposed in the trailing `#check` block rather than re-declared.
-/

universe u

open MeasureTheory ProbabilityTheory

public section

/-- Remark 8.12.2 (1). Let `X : Ω → ℝ` be a real-valued random variable on a discrete probability
space `p : PMF Ω` whose expectation exists (`Integrable X p.toMeasure`). Then the terms of the
expectation series `∑_ω X(ω) P(ω)` can be regrouped over the level sets of `X` without affecting its
value: `∑' ω, X ω * (p ω).toReal = ∑' s, s * ((p.map X) s).toReal`, the right-hand series being
indexed by the image `S` of `X` with `(p.map X) s = P[X = s]`. -/
theorem expectation_fiberwise_tsum {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) (hX : Integrable X p.toMeasure) :
    ∑' ω, X ω * (p ω).toReal = ∑' s, s * ((p.map X) s).toReal := sorry

/-- Remark 8.12.2 (2). Equation (8.19). Let `X : Ω → ℝ` be a real-valued random variable on a
discrete probability space `p : PMF Ω` whose expectation exists (`Integrable X p.toMeasure`). Then
`E[X] = ∑_{s∈S} s · P[X = s]`, i.e. `∫ ω, X ω ∂p.toMeasure = ∑' s, s * ((p.map X) s).toReal`, where
`S` is the image of `X` and `(p.map X) s = P[X = s]`. -/
theorem expectation_eq_tsum_image {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) (hX : Integrable X p.toMeasure) :
    ∫ ω, X ω ∂p.toMeasure = ∑' s, s * ((p.map X) s).toReal := sorry

/-- Remark 8.12.2 (3). Equation (8.20). Let `X : Ω → ℝ` be a real-valued random variable on a
discrete probability space `p : PMF Ω`, and let `f : ℝ → ℝ`. If the expectation of `f(X)` exists
(`Integrable (fun ω ↦ f (X ω)) p.toMeasure`), then `E[f(X)] = ∑_{s∈S} f(s) · P[X = s]`, i.e.
`∫ ω, f (X ω) ∂p.toMeasure = ∑' s, f s * ((p.map X) s).toReal`, where `S` is the image of `X` and
`(p.map X) s = P[X = s]`. -/
theorem expectation_comp_eq_tsum_image {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) (f : ℝ → ℝ) (hf : Integrable (fun ω ↦ f (X ω)) p.toMeasure) :
    ∫ ω, f (X ω) ∂p.toMeasure = ∑' s, f s * ((p.map X) s).toReal := sorry

end

-- Remark 8.12.2 canonical reuse: `ENNReal.tsum_fiberwise` and `HasSum.prod_fiberwise` are the
-- canonical series-regrouping owners behind clause (1); `MeasureTheory.integral_map` /
-- `MeasureTheory.lintegral_map` and `MeasureTheory.Measure.map_apply` are the measure-change owners
-- behind (8.19) and (8.20); `PMF.integral_eq_tsum` is the discrete expectation-as-series identity;
-- `PMF.toMeasure_apply_singleton` and `PMF.map_apply` supply the mass `P[X = s]` of the image `S`.
-- These owners are more general or differently layered than the source, so they are exposed here
-- only for reuse rather than re-declared.
#check @ENNReal.tsum_fiberwise
#check @HasSum.prod_fiberwise
#check @MeasureTheory.integral_map
#check @MeasureTheory.lintegral_map
#check @MeasureTheory.Measure.map_apply
#check @PMF.integral_eq_tsum
#check @PMF.toMeasure_apply_singleton
#check @PMF.map_apply

public section

/-- Regrouping by the actual output preserves both nonnegative part sums,
including when one is infinite. This yields (8.19) and (8.20). -/
theorem extended_expectation_comp_eq_image {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF Ω) (X : Ω → ℝ) (f : ℝ → ℝ) :
    p.ExistsExpectation (fun ω => f (X ω)) ↔ (p.map X).ExistsExpectation f := by sorry

theorem extended_expectation_comp_value_eq_image {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF Ω) (X : Ω → ℝ) (f : ℝ → ℝ)
    (h : p.ExistsExpectation (fun ω => f (X ω))) :
    p.extendedValue (fun ω => f (X ω)) = (p.map X).extendedValue f := by sorry

end
