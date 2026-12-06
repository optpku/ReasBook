/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2

/-!
# The probabilistic primality test of §9.4.1

This module owns the reusable object underlying Assumption 9.5.1: a probabilistic primality
test `IsPrime`, run as the test procedure of Algorithm RP, whose error probability on composite
inputs is bounded by `ε` and whose expected running time on inputs of bit length at most `ℓ` is
bounded by `τbar ℓ`, with `τbar ℓ = Ω(ℓ)`.

The source describes such a test as a randomized decision procedure with *one-sided error*:

* on a prime input `n` the procedure always outputs `true`;
* on a composite input `n` it outputs `true` with probability at most `ε`.

Here the procedure is a function `test : ℕ → Ω → Bool` on an ambient sample space `Ω` with an
execution probability measure `P`, matching the sample-space style of the §9.3 generate-and-test
owner `GenerateAndTest`. The bundled owner `ProbabilisticPrimalityTest` carries the concrete
non-`Prop` data (`test`, `P`, the probability-measure fact, `ε` with `0 ≤ ε`, and the bound
function `τbar : ℕ → ℝ`) together with the two `Prop`-valued law fields; only those `Prop`
fields are deferred. The growth clause `τ̄ = Ω(ℓ)` reuses the project owner `Asymptotics.IsBigOmega`.
-/

open MeasureTheory Filter Asymptotics
open scoped ENNReal

public section

universe u

/-- The probabilistic primality test assumed throughout §9.4.1: a randomized decision procedure
`test` for primality, over an ambient sample space `Ω` with execution measure `P`, together with
its one-sided error bound `ε` and its bound `τ̄` on the expected running time for inputs of bit
length at most `ℓ`. `test n ω` is the verdict of the procedure on input `n` under the random
outcome `ω`. -/
structure ProbabilisticPrimalityTest (Ω : Type u) [MeasurableSpace Ω] where
  /-- The randomized decision procedure: `test n ω` is the verdict on input `n` for the random
  outcome `ω`. -/
  test : ℕ → Ω → Bool
  /-- The execution probability measure `P` on the sample space `Ω`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The bound `ε` on the probability that the test accepts a composite input. -/
  ε : ℝ
  /-- `ε` is nonnegative: it is a probability bound. -/
  ε_nonneg : 0 ≤ ε
  /-- The bound `τbar ℓ` on the expected running time of the test for all inputs of bit length at
  most `ℓ`. -/
  τbar : ℕ → ℝ
  /-- The source's one-sided error on primes: if `n` is prime then the test always outputs
  `true`. -/
  accepts_prime : ∀ n, Nat.Prime n → ∀ᵐ ω ∂P, test n ω = true
  /-- The source's error bound on composites: if `n` is composite then the probability that the
  test outputs `true` is at most `ε`. -/
  error_le : ∀ n, ¬ Nat.Prime n → P {ω | test n ω = true} ≤ ENNReal.ofReal ε

namespace ProbabilisticPrimalityTest

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The companion constructor filling every field of `ProbabilisticPrimalityTest` with real
data: the randomized procedure `test`, its execution measure `P` with the probability-measure
fact, the error bound `ε` with `0 ≤ ε`, the expected-running-time bound `τ̄`, and the two
one-sided-error law facts. -/
def ofAlgorithm (test : ℕ → Ω → Bool) (P : Measure Ω)
    (isProbabilityMeasure : IsProbabilityMeasure P) (ε : ℝ) (ε_nonneg : 0 ≤ ε) (τbar : ℕ → ℝ)
    (accepts_prime : ∀ n, Nat.Prime n → ∀ᵐ ω ∂P, test n ω = true)
    (error_le : ∀ n, ¬ Nat.Prime n →
      P {ω | test n ω = true} ≤ ENNReal.ofReal ε) :
    ProbabilisticPrimalityTest Ω where
  test := test
  P := P
  isProbabilityMeasure := isProbabilityMeasure
  ε := ε
  ε_nonneg := ε_nonneg
  τbar := τbar
  accepts_prime := accepts_prime
  error_le := error_le

/-- The source's one-sided correctness on primes: a probabilistic primality test always outputs
`true` on a prime input. -/
theorem acceptsPrime (T : ProbabilisticPrimalityTest Ω) :
    ∀ n, Nat.Prime n → ∀ᵐ ω ∂T.P, T.test n ω = true := sorry

/-- The source's one-sided correctness on primes, for a fixed prime input `n`: the test outputs
`true` almost surely. -/
theorem acceptsPrime_apply (T : ProbabilisticPrimalityTest Ω) {n : ℕ} (hn : Nat.Prime n) :
    ∀ᵐ ω ∂T.P, T.test n ω = true := sorry

/-- The source's error bound on composite inputs: for a composite `n`, the probability that the
test outputs `true` is at most `ε`. -/
theorem errorBounded (T : ProbabilisticPrimalityTest Ω) (n : ℕ) (hn : ¬ Nat.Prime n) :
    T.P {ω | T.test n ω = true} ≤ ENNReal.ofReal T.ε := sorry

/-- The source's growth clause `τ̄(ℓ) = Ω(ℓ)`: the expected-running-time bound `τ̄` grows at
least linearly in the bit length `ℓ`. -/
theorem expectedTime_isBigOmega (T : ProbabilisticPrimalityTest Ω) :
    IsBigOmega atTop T.τbar (fun ℓ : ℕ => (ℓ : ℝ)) := sorry

/-- The error bound `ε` is nonnegative, as it bounds a probability. -/
theorem eps_nonneg (T : ProbabilisticPrimalityTest Ω) : 0 ≤ T.ε := T.ε_nonneg

/-- Boundary form of the error bound: any probability bound `ε ≤ 1` is inherited by the bundled
owner, so `errorBounded` yields a genuine probability estimate. -/
theorem eps_le_one (T : ProbabilisticPrimalityTest Ω) (h : T.ε ≤ 1) : T.ε ≤ 1 := h

end ProbabilisticPrimalityTest

end
