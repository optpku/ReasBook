/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.PMFExpectation
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.PMFExpectation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Theorem 8.12.1: expectation of a countable sum of nonnegative random variables

For a nonnegative sequence `X i` of real random variables on a discrete probability space
`p : PMF Ω`, each with finite expectation, the expectation of the pointwise nonnegative series
`X = ∑ i, X i` is the sum of the expectations, in the extended nonnegative values `ℝ≥0∞`.
Since the source allows both sides to be infinite, the pointwise series is read in `ℝ≥0∞` as
`∑' i, ENNReal.ofReal (X i ω)`, which is always defined (possibly `⊤`) and never a junk value; no
pointwise real summability hypothesis is needed for this form. When the series is pointwise
convergent in `ℝ`, the companion `expectation_ofReal_tsum` shows this is the expectation of
`X(ω) = ∑ i, X i(ω)` lifted by `ENNReal.ofReal`. A real-valued companion covers the finite case
where both the pointwise series and the series of expectations converge.

No independence or identical-distribution hypothesis is used: the result is the Tonelli
reordering of a nonnegative double sum.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators NNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Theorem 8.12.1 (1): canonical `ℝ≥0∞` form of the reordering of the nonnegative double sum. For a
sequence `X : ℕ → Ω → ℝ` of nonnegative random variables, the integral of the pointwise `ℝ≥0∞`
series of the lifted terms equals the series of the termwise `ℝ≥0∞` integrals:
`∫⁻ ω, ∑' i, ENNReal.ofReal (X i ω) ∂p.toMeasure = ∑' i, ∫⁻ ω, ENNReal.ofReal (X i ω) ∂p.toMeasure`.
The summand of the inner `tsum` is `ℝ≥0∞`-valued, so no finiteness or real summability hypothesis is
needed. -/
theorem lintegral_tsum_of_nonneg (p : PMF Ω) (X : ℕ → Ω → ℝ) (h_nonneg : ∀ i ω, 0 ≤ X i ω)
    (h_meas : ∀ i, Measurable (X i)) :
    ∫⁻ ω, ∑' i, ENNReal.ofReal (X i ω) ∂p.toMeasure =
      ∑' i, ∫⁻ ω, ENNReal.ofReal (X i ω) ∂p.toMeasure :=
  by
    exact lintegral_tsum (fun i => ((h_meas i).ennreal_ofReal).aemeasurable)

/-- Theorem 8.12.1 (2): source form in extended nonnegative values. Let `X : ℕ → Ω → ℝ` be a
sequence of nonnegative random variables, each with finite expectation
`p.HasFiniteExpectation (X i)`. Then the extended expectation of the pointwise series
equals the series of the extended termwise expectations:
`∫⁻ ω, ∑' i, ENNReal.ofReal (X i ω) ∂p.toMeasure =
  ∑' i, ENNReal.ofReal (∫ ω, X i ω ∂p.toMeasure)`.
No pointwise summability of `X i` is required, since the right-hand side is `ℝ≥0∞`-valued and
always defined, possibly as `⊤`. -/
theorem expectation_tsum_eq_tsum (p : PMF Ω) (X : ℕ → Ω → ℝ) (h_nonneg : ∀ i ω, 0 ≤ X i ω)
    (h_meas : ∀ i, Measurable (X i)) (h_finite : ∀ i, HasFiniteExpectation p (X i)) :
    ∫⁻ ω, ∑' i, ENNReal.ofReal (X i ω) ∂p.toMeasure =
      ∑' i, ENNReal.ofReal (∫ ω, X i ω ∂p.toMeasure) :=
  by
    rw [lintegral_tsum_of_nonneg p X h_nonneg h_meas]
    apply tsum_congr
    intro i
    symm
    apply ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall (h_nonneg i))
    refine ⟨(h_meas i).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (h_nonneg i))]
    rw [← p.restrict_toMeasure_support, lintegral_countable _ p.support_countable]
    let f : Ω → ℝ := fun w => X i w * (p w).toReal
    have hsum : Summable f := by
      simpa only [f, HasFiniteExpectation, abs_of_nonneg (h_nonneg i _)] using h_finite i
    have hpos (w : Ω) : 0 ≤ f w := mul_nonneg (h_nonneg i w) ENNReal.toReal_nonneg
    rw [show (∑' w : p.support, ENNReal.ofReal (X i w) * p.toMeasure {(w : Ω)}) =
        ∑' w : p.support, ENNReal.ofReal (f w) by
      apply tsum_congr
      intro w
      rw [p.toMeasure_apply_singleton w (measurableSet_singleton _)]
      change _ = ENNReal.ofReal (X i (w : Ω) * (p w).toReal)
      rw [ENNReal.ofReal_mul (h_nonneg i w), ENNReal.ofReal_toReal (p.apply_ne_top w)]]
    have hs : Function.support (fun w : Ω => ENNReal.ofReal (f w)) ⊆ p.support := by
      intro w hw
      by_contra h
      apply hw
      have hp : p w = 0 := by simpa [PMF.support] using h
      simp [f, hp]
    rw [tsum_subtype_eq_of_support_subset hs, ← ENNReal.ofReal_tsum_of_nonneg hpos hsum]
    exact ENNReal.ofReal_lt_top

/-- Theorem 8.12.1 (2), bridge to the source's pointwise sum `X = ∑' i, X i`. When the real series
`∑ i, X i ω` converges for every `ω` and the pointwise sum is integrable, the `ENNReal.ofReal` lift
of its integral is the integral of the `ℝ≥0∞` series of the lifted terms:
`ENNReal.ofReal (∫ ω, ∑' i, X i ω ∂p.toMeasure) =
  ∫⁻ ω, ∑' i, ENNReal.ofReal (X i ω) ∂p.toMeasure`.
`h_integrable` makes the real Bochner integral well-defined rather than a junk value. -/
theorem expectation_ofReal_tsum (p : PMF Ω) (X : ℕ → Ω → ℝ) (h_nonneg : ∀ i ω, 0 ≤ X i ω)
    (h_meas : ∀ i, Measurable (X i)) (h_finite : ∀ i, HasFiniteExpectation p (X i))
    (h_sum : ∀ ω, Summable (fun i ↦ X i ω))
    (h_integrable : Integrable (fun ω ↦ ∑' i, X i ω) p.toMeasure) :
    ENNReal.ofReal (∫ ω, ∑' i, X i ω ∂p.toMeasure) =
      ∫⁻ ω, ∑' i, ENNReal.ofReal (X i ω) ∂p.toMeasure :=
  by
    rw [ofReal_integral_eq_lintegral_ofReal h_integrable
      (Filter.Eventually.of_forall fun w => tsum_nonneg (fun i => h_nonneg i w))]
    simp_rw [ENNReal.ofReal_tsum_of_nonneg (fun i => h_nonneg i _) (h_sum _)]

/-- Theorem 8.12.1 (2), real-valued companion: under the source hypotheses, pointwise summability of
`X i`, integrability of the sum, and summability of the expectation series, the finite
expectation of `X = ∑. i, X i` is the sum of the expectations of the `X i`:
`∫ ω, ∑. i, X i ω ∂p.toMeasure =
  ∑. i, ∫ ω, X i ω ∂p.toMeasure`. -/
theorem expectation_tsum_eq_tsum_real (p : PMF Ω) (X : ℕ → Ω → ℝ)
    (h_nonneg : ∀ i ω, 0 ≤ X i ω) (h_meas : ∀ i, Measurable (X i))
    (h_finite : ∀ i, HasFiniteExpectation p (X i))
    (h_sum : ∀ ω, Summable (fun i ↦ X i ω))
    (h_integrable : Integrable (fun ω ↦ ∑' i, X i ω) p.toMeasure)
    (h_exp_summable : Summable (fun i ↦ ∫ ω, X i ω ∂p.toMeasure)) :
    ∫ ω, ∑' i, X i ω ∂p.toMeasure = ∑' i, ∫ ω, X i ω ∂p.toMeasure :=
  by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun w => tsum_nonneg (fun i => h_nonneg i w))
      (tsum_nonneg fun i => integral_nonneg (h_nonneg i))).mp
    rw [expectation_ofReal_tsum p X h_nonneg h_meas h_finite h_sum h_integrable,
      expectation_tsum_eq_tsum p X h_nonneg h_meas h_finite]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (h_nonneg i)) h_exp_summable).symm

end PMF

end ProbabilityTheory
