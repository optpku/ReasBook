/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Binomial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_8_CoinToss

/-!
# Definition 8.3.3: the binomial distribution

The distribution of the random variable `X` is called a *binomial distribution*; it is
parameterized by the success probability `p` of the underlying Bernoulli trial and by the number
of times `n` the trial is repeated. Concretely, `X` counts the successes in `n` independent
Bernoulli trials with success probability `p`, so its image is `{0, …, n}` and
`P {ω | X ω = k} = n.choose k · p^k · (1 - p)^(n - k)` (Example 8.18).

Mathlib already owns this notion: `ProbabilityTheory.binomial n p : Measure ℕ`, written
`Bin(n, p)`, is the law of the success count, `HasLaw X Bin(n, p) P` says "the distribution of
`X` is binomial with parameters `n` and `p`", and `binomial_singleton` records the source's closed
point-mass form. This file records the canonical reuse and the source-facing forward bridges
from `HasLaw` to the point masses of the binomial law at each `k ∈ ℕ`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval ENNReal

public section

namespace ProbabilityTheory

/-- Definition 8.3.3 (1): if the distribution of the random variable `X : Ω → ℕ` is the binomial
distribution with parameters `n` (the number of Bernoulli trials) and `p` (the success
probability), then every point mass has the closed form
`P {ω | X ω = k} = n.choose k · p^k · (1 - p)^(n - k)`. The mass `P {ω | X ω = k}` is the
singleton mass of the pushforward of `P` along `X`. -/
theorem hasLaw_binomial_mass {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ)
    (n : ℕ) (p : I) (hX : HasLaw X Bin(n, p) P) (k : ℕ) :
    P {ω | X ω = k} = ENNReal.ofReal ((n.choose k) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) :=
  sorry

/-- Definition 8.3.3 (2): singleton-mass form. A binomial random variable `X` with parameters
`n` and `p` has point mass `P {ω | X ω = k}` equal to the `Bin(n, p)`-mass of the singleton
`{k}` at every `k ∈ ℕ`. -/
theorem hasLaw_binomial_singleton {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : I} (hX : HasLaw X Bin(n, p) P) (k : ℕ) : P {ω | X ω = k} = Bin(n, p) {k} :=
  sorry

/-- Definition 8.3.3 (3): real-valued mass form. A binomial random variable `X` with parameters `n`
and `p` has `P.real {ω | X ω = k} = n.choose k · p^k · (1 - p)^(n - k)`, the closed form computed
in Example 8.18. -/
theorem hasLaw_binomial_real_singleton {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : I} (hX : HasLaw X Bin(n, p) P) (k : ℕ) :
    P.real {ω | X ω = k} = (n.choose k) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) :=
  sorry

/-- The actual number of heads in the product of `n` Bernoulli trials has the binomial law. -/
theorem coinToss_headCount_hasLaw_binomial (T : CoinToss) :
    HasLaw (CoinToss.headCount T) Bin(T.n, T.p) (CoinToss.law T) := by sorry

end ProbabilityTheory

-- Definition 8.3.3 canonical reuse: mathlib already owns the binomial distribution
-- `Bin(n, p)`, its point masses, its probability-measure instance, and the `HasLaw` predicate
-- spelling "the distribution of `X` is binomial with parameters `n` and `p`".
#check @ProbabilityTheory.binomial
#check @ProbabilityTheory.binomial_singleton
#check @ProbabilityTheory.binomial_real_singleton
#check @ProbabilityTheory.HasLaw
#check @ProbabilityTheory.HasLaw.measure_eq
#check @ProbabilityTheory.HasLaw.measureReal_eq
#check @ProbabilityTheory.isProbabilityMeasure_binomial
#check @ProbabilityTheory.binomial_one_eq_bernoulliMeasure
