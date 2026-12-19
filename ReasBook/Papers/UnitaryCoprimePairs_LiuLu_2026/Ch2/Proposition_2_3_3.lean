/-
Authors: Yankun Wang
-/

module

public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_3_2
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section
open MeasureTheory

/-!
# Proposition 2.3.3

Source passage (numbered Proposition 4.1 in the book): if the real random
variable `Y` with law `ν` has a Lebesgue density bounded by `C`, then for every
random variable `X` with law `μ`,

`d_K(μ, ν) ≤ √(2 * C * d_W(μ, ν))`,

where `d_K` and `d_W` are the Kolmogorov and Wasserstein test-function metrics
of Definition 2.3.2.
-/

namespace ProbabilityMetric

/- Proposition 2.3.3. If the law `ν` has a Lebesgue density `density` bounded
by `C > 0`, then for every law `μ` the Kolmogorov metric is bounded by
`√(2 * C * d_W(μ, ν))`, where `d_W` is the test-function metric for the source
family of `1`-Lipschitz functions.

The hypotheses state that `density` is measurable and bounded almost everywhere
by `ENNReal.ofReal C`, that `ν` is the measure with density `density`, and that
the absolute integral differences against `1`-Lipschitz tests are bounded above,
so the test-function supremum defining `d_W` is finite. -/
/-- First moments specify the finite-Wasserstein domain. No proof is asserted. -/
def DensityComparisonStatement : Prop :=
  ∀ (C : ℝ), 0 < C → ∀ (μ ν : ProbabilityMeasure ℝ) (density : ℝ → ENNReal),
    Measurable density →
    (ν : Measure ℝ) = (volume : Measure ℝ).withDensity density →
    (∀ᵐ x ∂(volume : Measure ℝ), density x ≤ ENNReal.ofReal C) →
    Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) →
    Integrable (fun x : ℝ ↦ x) (ν : Measure ℝ) →
    kolmogorovMetric μ ν ≤ Real.sqrt (2 * C * wassersteinMetric μ ν)

end ProbabilityMetric
end
