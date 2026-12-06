/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2_SampleMean

-- Remark 8.5.5 turns the linear-in-`n` Chebyshev estimate of eq. (8.27) into the
-- exponential-in-`n` Chernoff bound of Theorem 8.24 once the `0/1`-valued family
-- `{X_i}_{i ∈ I}` is *mutually* independent (so the sum, equivalently the sample mean, is
-- binomial). Mutual independence is mathlib's `ProbabilityTheory.iIndepFun`; the `0/1` law is
-- `Ber(1, 0, p) := bernoulliMeasure 1 0 p` and the binomial reading is `Bin(n, p) := binomial n p`,
-- all owned by mathlib.
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw

/-!
# Remark 8.5.5: the Chernoff bound for mutually independent `0/1`-valued variables

The bound on the right-hand side of the Chebyshev estimate (8.27) decreases only linearly in `n`.
The source records that if the family `{X_i}_{i ∈ I}` is upgraded from pairwise to *mutually*
independent — so that `Σ_i X_i`, equivalently the sample mean `X`, has a binomial distribution —
one obtains a much better bound that decreases exponentially in `n`, namely the Chernoff bound of
Theorem 8.24 for `0 < p < 1`, `q := 1 - p` and every `ε > 0`:

  (i)   `P[X - p ≥ ε]  ≤ e^{-n ε² / (2q)}`
  (ii)  `P[X - p ≤ -ε] ≤ e^{-n ε² / (2p)}`
  (iii) `P[|X - p| ≥ ε] ≤ 2 e^{-n ε² / 2}`

with `n := |I|` and `X` the sample mean `(1/n) Σ_i X_i`. The three inequalities are stated below as
atomic source-faithful theorems (proof bodies are deferred in the statement stage). The umbrella
claim "decreases exponentially in `n`" is owned by mathlib's sub-Gaussian sum tail
`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` (the raw Chernoff engine being
`ProbabilityTheory.measure_ge_le_exp_mul_mgf`); the general owner is recorded in the reuse block at
the end of the file rather than re-declared.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval

universe u v

@[expose] public section

/-- Remark 8.5.5 (1): upper Chernoff tail. Let `{X_i}_{i ∈ I}` be a finite, non-empty, mutually
independent family (`iIndepFun X μ`) of `0/1`-valued random variables, each `1` with probability `p`
and `0` with probability `q = 1 - p` (`HasLaw (X i) Ber(1, 0, p) μ`), with `0 < p < 1`. Then for
every `ε > 0`, `P[X - p ≥ ε] ≤ e^{-n ε² / (2q)}`, where `n := |I|`, `q := 1 - p` and `X` is the
sample mean `(1/n) Σ_i X_i`; as a real-valued probability inequality,
`μ.real {ω | ε ≤ sampleMean X ω - p} ≤ Real.exp (-(n) ε² / (2 (1 - p)))`. -/
theorem chernoff_bound_sampleMean_upper {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ}
    {p : unitInterval} (hX : iIndepFun X μ)
    (hBer : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 p) μ)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ sampleMean X ω - (p : ℝ)} ≤
      Real.exp (-(Fintype.card ι : ℝ) * ε ^ 2 / (2 * (1 - (p : ℝ)))) := sorry

/-- Remark 8.5.5 (2): lower Chernoff tail. Under the same hypotheses as clause (1), for every
`ε > 0`, `P[X - p ≤ -ε] ≤ e^{-n ε² / (2p)}`, i.e.
`μ.real {ω | sampleMean X ω - p ≤ -ε} ≤ Real.exp (-(n) ε² / (2 p))`. This is clause (1) with `X_i`
replaced by `1 - X_i` and the roles of `p` and `q = 1 - p` exchanged. -/
theorem chernoff_bound_sampleMean_lower {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ}
    {p : unitInterval} (hX : iIndepFun X μ)
    (hBer : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 p) μ)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | sampleMean X ω - (p : ℝ) ≤ -ε} ≤
      Real.exp (-(Fintype.card ι : ℝ) * ε ^ 2 / (2 * (p : ℝ))) := sorry

/-- Remark 8.5.5 (3): two-sided Chernoff tail. Under the same hypotheses as clause (1), for every
`ε > 0`, `P[|X - p| ≥ ε] ≤ 2 e^{-n ε² / 2}`, i.e.
`μ.real {ω | ε ≤ |sampleMean X ω - p|} ≤ 2 * Real.exp (-(n) ε² / 2)`. This follows from clauses (1)
and (2) and the fact `1 - p ≤ 1` and `p ≤ 1`. -/
theorem chernoff_bound_sampleMean_abs {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ}
    {p : unitInterval} (hX : iIndepFun X μ)
    (hBer : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 p) μ)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |sampleMean X ω - (p : ℝ)|} ≤
      2 * Real.exp (-(Fintype.card ι : ℝ) * ε ^ 2 / 2) := sorry

end

-- Remark 8.5.5 canonical reuse: mutual independence is mathlib's `iIndepFun`, the `0/1` law is
-- `Ber(1, 0, p)` and the binomial reading is `Bin(n, p)`; the umbrella "the tail decreases
-- exponentially in `n`" is exactly mathlib's sub-Gaussian / Hoeffding sum tail
-- `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` (and its `Finset.range` form), whose raw
-- engine is the Markov-with-exponential-integrating-factor bound `measure_ge_le_exp_mul_mgf`
-- (with lower-tail companion `measure_le_le_exp_mul_mgf`) behind the source's eq. (8.28). These
-- owners are more general than the source (arbitrary `iIndepFun` sub-Gaussian families rather than
-- `0/1`-valued variables), so they are exposed here only for reuse.
#check @ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
#check @ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
#check @ProbabilityTheory.measure_ge_le_exp_mul_mgf
#check @ProbabilityTheory.measure_le_le_exp_mul_mgf
#check @ProbabilityTheory.iIndepFun
#check @ProbabilityTheory.bernoulliMeasure
#check @ProbabilityTheory.binomial
