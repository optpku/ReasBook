/-
Authors: Yankun Wang
-/

module

public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_3_1_ProbabilityMetric

@[expose] public section
open MeasureTheory

/-!
# Definition 2.3.2

For random variables `X` and `Y` with respective laws `μ` and `ν` on `ℝ`, and a
family `H` of test functions, the probability metric is

`d_H μ ν = sup { |∫ h ∂μ - ∫ h ∂ν| | h ∈ H }`,

where `H` is a family of test functions.

The two standard test families are:

(i) `H` consisting of the half-line indicators `hₓ y` equal to `1` if `y ≤ x`
and `0` otherwise, giving the Kolmogorov metric
`d_K μ ν = sup_x |P(X ≤ x) - P(Y ≤ x)|`;

(ii) `H` the `1`-Lipschitz functions, giving the Wasserstein metric.

The source prose also notes that the Kolmogorov metric reflects weak
convergence and that a proposition relates `d_K` and `d_W`; those claims belong
to the following item and are not restated here.
-/

namespace ProbabilityMetric

/-- Definition 2.3.2. The displayed formula: for a family `H` of test functions
and laws `μ`, `ν` on `ℝ`, the probability metric is the supremum over `h ∈ H`
of `|∫ h ∂μ - ∫ h ∂ν|`, with `probabilityMetric` and `integralAsMeasure` the
canonical owners from Definition 2.3.1. -/
theorem probabilityMetric_eq_sSup_diff (H : Set (ℝ → ℝ)) (μ ν : ProbabilityMeasure ℝ) :
    probabilityMetric H μ ν =
      sSup {r : ℝ | ∃ h ∈ H, r = |integralAsMeasure μ h - integralAsMeasure ν h|} :=
  rfl

/-- The half-line indicator test `hₓ(y) = 1` if `y ≤ x` and `0` otherwise. -/
noncomputable def halfLineIndicator (x : ℝ) : ℝ → ℝ := fun y ↦ if y ≤ x then 1 else 0

/-- The test family for the Kolmogorov metric: indicators of the half-lines
`(-∞, x]`, that is, `hₓ(y) = 1` if `y ≤ x` and `hₓ(y) = 0` otherwise. -/
def kolmogorovTestFamily : Set (ℝ → ℝ) :=
  {h | ∃ x : ℝ, h = halfLineIndicator x}

/-- The Kolmogorov metric: the test-function metric for half-line indicator
tests. -/
noncomputable def kolmogorovMetric (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  probabilityMetric kolmogorovTestFamily μ ν

/-- The defining formula for the Kolmogorov metric. -/
theorem kolmogorovMetric_def (μ ν : ProbabilityMeasure ℝ) :
    kolmogorovMetric μ ν = probabilityMetric kolmogorovTestFamily μ ν :=
  rfl

/-- Pending bridge from indicator integrals to half-line probabilities. -/
def KolmogorovCDFStatement : Prop := ∀ μ ν : ProbabilityMeasure ℝ,
    kolmogorovMetric μ ν =
      sSup (Set.range fun x : ℝ ↦
        |(μ : Measure ℝ).real (Set.Iic x) - (ν : Measure ℝ).real (Set.Iic x)|)

/-- Definition 2.3.2 (1). The Kolmogorov test family consists exactly of the
half-line indicators `hₓ(y) = 1` if `y ≤ x` and `0` otherwise. -/
theorem mem_kolmogorovTestFamily_iff (h : ℝ → ℝ) :
    h ∈ kolmogorovTestFamily ↔ ∃ x : ℝ, h = halfLineIndicator x :=
  Iff.rfl

/-- The test family for the Wasserstein metric: the `1`-Lipschitz functions
`ℝ → ℝ`. -/
def wassersteinTestFamily : Set (ℝ → ℝ) :=
  {h | LipschitzWith 1 h}

/-- The Wasserstein metric: the test-function metric for `1`-Lipschitz tests. -/
noncomputable def wassersteinMetric (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  probabilityMetric wassersteinTestFamily μ ν

/-- The defining formula for the Wasserstein metric. -/
theorem wassersteinMetric_def (μ ν : ProbabilityMeasure ℝ) :
    wassersteinMetric μ ν = probabilityMetric wassersteinTestFamily μ ν :=
  rfl

/-- Definition 2.3.2 (2). The Wasserstein metric is the probability metric for
the `1`-Lipschitz test functions `wassersteinTestFamily = {h : ℝ → ℝ | LipschitzWith 1 h}`,
i.e. `{h : ℝ → ℝ | |h x - h y| ≤ |x - y|}` for all `x y`. -/
theorem wassersteinMetric_eq_probabilityMetric (μ ν : ProbabilityMeasure ℝ) :
    wassersteinMetric μ ν =
      probabilityMetric {h : ℝ → ℝ | LipschitzWith 1 h} μ ν :=
  rfl

end ProbabilityMetric
