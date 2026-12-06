/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_6_Dice

/-!
# Example 8.1.6: guessing a value that appears on either of two dice

Alice rolls two fair dice and asks Bob to guess a value that appears on either of the two dice
(without looking). The situation is modelled by the uniform distribution on the sample space
`Ω = {1, …, 6} × {1, …, 6}`, where a pair `(s, t)` records the first die `s` and the second die
`t`.

For `k = 1, …, 6`, `𝒜_k` is the event that the first die is `k`, `ℬ_k` the event that the second
die is `k`, and `𝒞_k = 𝒜_k ∪ ℬ_k` the event that `k` appears on either die. No matter which `k`
Bob chooses, inclusion–exclusion gives the probability that his guess is correct,
`P[𝒞_k] = P[𝒜_k] + P[ℬ_k] - P[𝒜_k ∩ ℬ_k] = 1/6 + 1/6 - 1/36 = 11/36`, which is slightly less
than the naive estimate `P[𝒜_k] + P[ℬ_k]`.

The reusable sample space, uniform distribution, and events live in `Ch8.Example_8_1_6_Dice`;
the labelled, source-facing numeric declarations over that owner are collected below.
-/

open MeasureTheory ProbabilityTheory

namespace Dice

/-- `Example 8.1.6`. Alice rolls two fair dice, modelled by the uniform distribution on
`Ω = {1, …, 6} × {1, …, 6}`, and asks Bob to guess a value `k` appearing on either die. The event
`𝒞_k = 𝒜_k ∪ ℬ_k` that `k` appears on either of the two dice has probability `11/36`; by
inclusion–exclusion this is `P[𝒜_k] + P[ℬ_k] - P[𝒜_k ∩ ℬ_k] = 1/6 + 1/6 - 1/36`. -/
public theorem prob_appearsOnEither (k : Fin 6) : distribution (appearsOnEither k) = 11 / 36 := sorry

/-- For each `k`, the event `𝒜_k` that the first die is `k` has probability `1/6`. -/
public theorem prob_firstDie (k : Fin 6) : distribution (firstDie k) = 1 / 6 := sorry

/-- For each `k`, the event `ℬ_k` that the second die is `k` has probability `1/6`. -/
public theorem prob_secondDie (k : Fin 6) : distribution (secondDie k) = 1 / 6 := sorry

/-- For each `k`, the probability that both dice show `k` is `1/36`: the intersection
`𝒜_k ∩ ℬ_k` is the single outcome `(k, k)`. -/
public theorem prob_both (k : Fin 6) : distribution (firstDie k ∩ secondDie k) = 1 / 36 := sorry

/-- Inclusion–exclusion for `𝒞_k = 𝒜_k ∪ ℬ_k`, in the additive `ENNReal`-safe form
`P[𝒜_k ∪ ℬ_k] + P[𝒜_k ∩ ℬ_k] = P[𝒜_k] + P[ℬ_k]`. -/
public theorem prob_union_add_inter (k : Fin 6) :
    distribution (firstDie k ∪ secondDie k) + distribution (firstDie k ∩ secondDie k) =
      distribution (firstDie k) + distribution (secondDie k) := sorry

/-- The correct-guess probability `P[𝒞_k] = 11/36` is *slightly less than* the naive estimate
`P[𝒜_k] + P[ℬ_k] = 1/3` from (8.3). -/
public theorem prob_appearsOnEither_lt (k : Fin 6) :
    distribution (appearsOnEither k) < distribution (firstDie k) + distribution (secondDie k) :=
  sorry

end Dice

/-
Canonical reuse. The uniform distribution on a finite sample space is Mathlib's
`ProbabilityTheory.uniformOn Set.univ`, which is a probability measure and whose value on an event
is the cardinality ratio `#event / #Ω`; inclusion–exclusion for two events is recorded by
`MeasureTheory.measure_union_add_inter`. These canonical owners are checked below; the numeric
values `1/6`, `1/36` and `11/36` of the example are the labelled declarations above.
-/
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.uniformOn_apply_finset
#check @ProbabilityTheory.uniformOn_union
#check @MeasureTheory.measure_union_add_inter
