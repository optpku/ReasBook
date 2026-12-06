/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_14_RandomBitPrimeTrace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_13_PrimeInterval
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PrimeGeneration
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Runtime costs of Algorithm `RP′` (source §10.3.3, Proposition 10.3.14)

`RP′` samples uniform `ℓ`-bit candidates and runs the `k`-round Miller–Rabin test on each until
one is prime. The probability that one draw is prime is the prime density
`(π(2^ℓ) − π(2^(ℓ-1))) / 2^(ℓ-1)` of the `ℓ`-bit interval, and the expected number of draws is its
reciprocal `2^(ℓ-1) / (π(2^ℓ) − π(2^(ℓ-1)))`. This module records the expected number of rounds
`expectedRoundCountRPBit`, the expected cost of one round `roundCostRPBit`, the trial-division cost
`trialDivisionCost`, and the resulting expected running times `expectedRuntimeRPBit` and
`expectedRuntimeRPBitTrial` as explicit real data, together with the source's two `O` estimates.
The estimates use the source's fixed auxiliary parameter `k`, absorbed into the multiplicative
constant of `O(ℓ⁴ + k ℓ³)` and `O(ℓ⁴ / len(ℓ) + k ℓ³)`.
-/

open Filter Asymptotics
open scoped Topology

@[expose] public section

namespace Ch10

open ANTLocal.Primality ANTLocal.RandomPrime ANTLocal.PrimeGeneration

/-- The first-trial mean number of executed MR rounds, charged at the cubic bit-cost budget. -/
noncomputable def roundCostRPBit (l k : ℕ) : ℝ :=
  (l : ℝ)^3 * (∑ n ∈ bitWindow l, expectedRounds n k) / ((bitWindow l).card : ℝ)

/-- The unfolding of the per-round cost `Ch10.roundCostRPBit`. -/
theorem roundCostRPBit_def (l k : ℕ) :
    roundCostRPBit l k =
      (l : ℝ)^3 * (∑ n ∈ bitWindow l, expectedRounds n k) / ((bitWindow l).card : ℝ) := rfl

/-- The first-trial mean number of executed trial divisions, charged at the linear bit-cost budget. -/
noncomputable def trialDivisionCost (l : ℕ) : ℝ :=
  (l : ℝ) * (∑ n ∈ bitWindow l, (trialCount n l : ℝ)) / ((bitWindow l).card : ℝ)

/-- The unfolding of the trial-division cost `Ch10.trialDivisionCost`. -/
theorem trialDivisionCost_def (l : ℕ) :
    trialDivisionCost l =
      (l : ℝ) * (∑ n ∈ bitWindow l, (trialCount n l : ℝ)) / ((bitWindow l).card : ℝ) := rfl

/-- The inverse prime density bounds the expected number of trials until acceptance. -/
noncomputable def expectedRoundCountRPBit (l : ℕ) : ℝ :=
  if 2 ≤ l then (2 : ℝ) ^ (l - 1) / (twoPowPrimeCount l : ℝ) else 0

/-- The defining unfolding of the expected round count `Ch10.expectedRoundCountRPBit`. -/
theorem expectedRoundCountRPBit_def (l : ℕ) :
    expectedRoundCountRPBit l =
      if 2 ≤ l then (2 : ℝ) ^ (l - 1) / (twoPowPrimeCount l : ℝ) else 0 := sorry

/-- Bertrand's postulate as used in §10.3.3: the number of `ℓ`-bit primes is at least
`2^(ℓ-1) / ℓ` up to a positive constant, for every `ℓ ≥ 2`. -/
theorem twoPowPrimeCount_lowerBound :
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, 2 ≤ l →
      c * (2 : ℝ) ^ (l - 1) / (l : ℝ) ≤ (twoPowPrimeCount l : ℝ) := sorry

/-- Corollary of the Bertrand lower bound: the reciprocal prime density
`2^(ℓ-1) / (π(2^ℓ) − π(2^(ℓ-1)))` is `O(ℓ)` along `ℓ → ∞`. -/
theorem expectedRoundCountRPBit_isBigO :
    IsBigO atTop expectedRoundCountRPBit (fun l : ℕ ↦ (l : ℝ)) := sorry

/-- A cost envelope for ordinary RP′ using the inverse prime density. -/
noncomputable def expectedRuntimeRPBit (l k : ℕ) : ℝ :=
  if 2 ≤ l then expectedRoundCountRPBit l * roundCostRPBit l k else 0

/-- The defining unfolding of the expected running time `Ch10.expectedRuntimeRPBit`. -/
theorem expectedRuntimeRPBit_def (l k : ℕ) :
    expectedRuntimeRPBit l k =
      if 2 ≤ l then expectedRoundCountRPBit l * roundCostRPBit l k else 0 := sorry

/-- A cost envelope for sieved RP′ using the actual number of executed rounds and divisions. -/
noncomputable def expectedRuntimeRPBitTrial (l k : ℕ) : ℝ :=
  if 2 ≤ l then
    expectedRoundCountRPBit l *
      ((l : ℝ)^3 * (∑ n ∈ bitWindow l, mrsExpectedRounds n k l) / ((bitWindow l).card : ℝ) +
        trialDivisionCost l)
  else 0

/-- The defining unfolding of the expected running time with trial division
`Ch10.expectedRuntimeRPBitTrial`. -/
theorem expectedRuntimeRPBitTrial_def (l k : ℕ) :
    expectedRuntimeRPBitTrial l k =
      if 2 ≤ l then
        expectedRoundCountRPBit l *
      ((l : ℝ)^3 * (∑ n ∈ bitWindow l, mrsExpectedRounds n k l) / ((bitWindow l).card : ℝ) +
        trialDivisionCost l)
      else 0 := sorry

/-- The number of divisions actually executed before rejection or exhaustion. -/
noncomputable def trialDivisionCount (n : ℕ) : ℕ :=
  trialCount n (Nat.size n)

/-- The defining unfolding of `Ch10.trialDivisionCount`. -/
theorem trialDivisionCount_def (n : ℕ) :
    trialDivisionCount n = trialCount n (Nat.size n) := rfl

/-- The trial-division cost `Ch10.trialDivisionCost l = ℓ⁴ / len(ℓ)` is bounded by the cubic cost
`ℓ³` of the Miller–Rabin rounds up to the factor `ℓ / len(ℓ)`: since `len(ℓ) = Nat.size ℓ ≥ 1` for
`ℓ ≥ 1`, each trial division of an `ℓ`-bit candidate is at most `ℓ³` operations. -/
theorem trialDivisionCost_le (l : ℕ) (hl : 1 ≤ l) :
    trialDivisionCost l ≤ (l : ℝ) ^ 3 * (l : ℝ) := sorry

/-- Re-export of the labelled clause `Ch10.expectedRuntimeRPBit_isBigO` of Proposition 10.3.14:
with a fixed auxiliary Miller–Rabin parameter `k ≥ 1` and an expected round count bounded by
`O(ℓ)` (`expectedRoundCountRPBit l ≤ C · l`), the expected running time `expectedRuntimeRPBit` is
`O(ℓ⁴ + k ℓ³)` along `ℓ → ∞`. The labelled statement is owned by
`Ch10/Proposition_10_3_14.lean`. -/
theorem expectedRuntimeRPBit_isBigO_of_le (k : ℕ) (hk : 1 ≤ k)
    (hround : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, expectedRoundCountRPBit l ≤ C * (l : ℝ)) :
    IsBigO atTop (fun l : ℕ ↦ expectedRuntimeRPBit l k)
      (fun l : ℕ ↦ (l : ℝ) ^ 4 + (k : ℝ) * (l : ℝ) ^ 3) := sorry

/-- Re-export of the labelled clause `Ch10.expectedRuntimeRPBit_isBigO_trialDivision` of
Proposition 10.3.14: with a fixed auxiliary Miller–Rabin parameter `k ≥ 1` and an expected round
count bounded by `O(ℓ)`, the expected running time with trial division
`Ch10.expectedRuntimeRPBitTrial` is `O(ℓ⁴ / len(ℓ) + k ℓ³)` along `ℓ → ∞`, where
`len(ℓ) = Nat.size ℓ`. The labelled statement is owned by `Ch10/Proposition_10_3_14.lean`. -/
theorem expectedRuntimeRPBitTrial_isBigO_of_le (k : ℕ) (hk : 1 ≤ k)
    (hround : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, expectedRoundCountRPBit l ≤ C * (l : ℝ)) :
    IsBigO atTop (fun l : ℕ ↦ expectedRuntimeRPBitTrial l k)
      (fun l : ℕ ↦ (l : ℝ) ^ 4 / (Nat.size l : ℝ) + (k : ℝ) * (l : ℝ) ^ 3) := sorry

end Ch10

end
