/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Finite expectation of a real random variable on a discrete probability space

The reusable core of Definition 8.12.1: the Prop-valued predicate `PMF.HasFiniteExpectation`,
its absolute-convergence normal form, its bridge to `MeasureTheory.Integrable`, the
integral-as-series value bridge, and reorder-invariance of the defining series.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u}

/-- Definition 8.12.1 (2). A real-valued random variable `X` on a discrete probability space
`p : PMF Ω` *has finite expectation* (equivalently, `E[X]` is finite) when the expectation series
`∑_ω X(ω) P(ω)` converges absolutely, i.e. the series of weighted absolute values
`|X ω| * (p ω).toReal` is summable. This predicate is the reusable owner of the source's
finite-expectation terminology; the signed series `∑_ω X(ω) P(ω)` is the companion bridge
`hasFiniteExpectation_iff_summable_signed`, and `hasFiniteExpectation_iff_integrable` bridges the
predicate to `MeasureTheory.Integrable X p.toMeasure`. -/
noncomputable def HasFiniteExpectation (p : PMF Ω) (X : Ω → ℝ) : Prop :=
  Summable fun ω ↦ |X ω| * (p ω).toReal

/-- Defining formula for `PMF.HasFiniteExpectation`: `X` has finite expectation with respect to `p`
exactly when the series of weighted absolute values `|X ω| * (p ω).toReal` is summable, i.e. the
expectation series `∑_ω X(ω) P(ω)` converges absolutely. -/
theorem hasFiniteExpectation_def (p : PMF Ω) (X : Ω → ℝ) :
    HasFiniteExpectation p X ↔ Summable fun ω ↦ |X ω| * (p ω).toReal :=
  sorry

/-- The source's literal reading of finite expectation: `X` has finite expectation with respect to
`p` exactly when the expectation series *converges absolutely*, i.e. the series of absolute-value
summands `|X ω| * (p ω).toReal` is summable. The nonnegativity of the weights is recorded by
`toReal_of_pmf_nonneg`, which restates the point-mass fact `0 ≤ (p ω).toReal`. -/
theorem hasFiniteExpectation_iff_summable_abs (p : PMF Ω) (X : Ω → ℝ) :
    HasFiniteExpectation p X ↔ Summable fun ω ↦ |X ω| * (p ω).toReal :=
  sorry

/-- Bridge from absolute convergence to summability of the signed expectation series
`∑_ω X(ω) P(ω) = ∑' ω, X ω * (p ω).toReal`: the signed weighted series is summable exactly when
`X` has finite expectation. This is the form consumed by the expectation-value lemmas and by
reorder-invariance `expectation_reorder`. -/
theorem hasFiniteExpectation_iff_summable_signed (p : PMF Ω) (X : Ω → ℝ) :
    HasFiniteExpectation p X ↔ Summable fun ω ↦ X ω * (p ω).toReal :=
  sorry

/-- The point mass of a probability distribution is nonnegative: `0 ≤ P(ω) = (p ω).toReal`. This
is the side condition making `|X ω| * (p ω).toReal` the source's absolute-value weight
`|X(ω)| P(ω)`. -/
theorem toReal_of_pmf_nonneg (p : PMF Ω) (ω : Ω) : 0 ≤ (p ω).toReal :=
  sorry

/-- The absolute-value series `∑_ω |X(ω)| P(ω) = ∑' ω, |X ω| * (p ω).toReal` is summable exactly
when `X` has finite expectation; this is the reverse direction of the source's
absolute-convergence criterion, using nonnegativity of the point masses. -/
theorem summable_abs_weighted (p : PMF Ω) (X : Ω → ℝ) :
    Summable (fun ω ↦ |X ω| * (p ω).toReal) ↔ HasFiniteExpectation p X :=
  sorry

/-- Bridge from the series-level predicate to the canonical finiteness owner: for a discrete
probability space, `X` has finite expectation with respect to `p` exactly when `X` is integrable
with respect to `p.toMeasure`. -/
theorem hasFiniteExpectation_iff_integrable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) :
    HasFiniteExpectation p X ↔ Integrable X p.toMeasure :=
  sorry

/-- Value form of clause (1) in mathlib's own weighted-series form: the expectation
`E[X] = ∫ ω, X ω ∂p.toMeasure` equals the discrete series
`∑_ω P(ω) X(ω) = ∑' ω, (p ω).toReal • X ω` whenever `X` is integrable. This instantiates
`PMF.integral_eq_tsum`; the product-order reading `∑' ω, X ω * (p ω).toReal` is the separate
bridge `expectation_eq_tsum_mul`. -/
theorem expectation_eq_tsum [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) (hX : Integrable X p.toMeasure) :
    ∫ ω, X ω ∂p.toMeasure = ∑' ω, (p ω).toReal • X ω :=
  sorry

/-- Bridge from the weighted-series value form to the source's product-order reading of the
expectation series: the expectation equals `∑_ω X(ω) P(ω) = ∑' ω, X ω * (p ω).toReal` whenever `X`
is integrable. -/
theorem expectation_eq_tsum_mul [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (X : Ω → ℝ) (hX : Integrable X p.toMeasure) :
    ∫ ω, X ω ∂p.toMeasure = ∑' ω, X ω * (p ω).toReal :=
  sorry

/-- Definition 8.12.1 (3). Reorder-invariance of the expectation series: if `X` has finite
expectation with respect to `p`, then the defining series converges to the same value for any
ordering `e : Ω ≃ Ω` of its terms,
`∑_ω X(e ω) P(e ω) = ∑_ω X(ω) P(ω)`. -/
theorem expectation_reorder (p : PMF Ω) (X : Ω → ℝ) (h : HasFiniteExpectation p X) (e : Ω ≃ Ω) :
    ∑' ω, X (e ω) * (p (e ω)).toReal = ∑' ω, X ω * (p ω).toReal :=
  sorry

end PMF

end ProbabilityTheory
