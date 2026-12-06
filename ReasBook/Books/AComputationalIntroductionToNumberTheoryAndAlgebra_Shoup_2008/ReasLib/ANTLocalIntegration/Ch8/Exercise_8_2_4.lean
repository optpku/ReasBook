/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

/-!
# `Exercise 8.2.4`: independence for three fair coin tosses

Three fair coins are tossed independently, so the sample space is `Fin 3 → Bool` with the uniform
distribution. The events are `𝒜 = {at least two heads}`, `ℬ = {the number of heads is odd}`, and
`𝒞 = {the third coin is heads}`. The source question is answered completely: `𝒜` and `ℬ` are
independent (both have probability `1 / 2` and their intersection has probability `1 / 4`),
`𝒜` and `𝒞` are not independent, and `ℬ` and `𝒞` are independent.

The coin-tossing space and the three events are concrete data; the three independence verdicts are
stated as separate declarations so that later stages can reuse each clause on its own.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

/-- The outcome space of three fair coin tosses: a function assigning a coin face to each of the
three coins `0, 1, 2`. -/
abbrev threeCoinSpace : Type := Fin 3 → Bool

/-- The uniform probability measure on the `2 ^ 3 = 8` outcomes of three fair coin tosses. -/
noncomputable def threeCoinMeasure : Measure threeCoinSpace :=
  (PMF.uniformOfFintype threeCoinSpace).toMeasure

/-- The number of heads among the three coins. -/
def headCount (ω : threeCoinSpace) : ℕ :=
  ∑ i : Fin 3, if ω i then 1 else 0

/-- Event `𝒜`: at least two of the three coins are heads. -/
def eventAtLeastTwoHeads : Set threeCoinSpace :=
  {ω | 2 ≤ headCount ω}

/-- Event `ℬ`: the number of heads is odd. -/
def eventOddHeadCount : Set threeCoinSpace :=
  {ω | Odd (headCount ω)}

/-- Event `𝒞`: the third coin is heads. -/
def eventThirdCoinHeads : Set threeCoinSpace :=
  {ω | ω 2 = true}

/-- `Exercise 8.2.4` (1). The event `𝒜` that at least two coins are heads and the event `ℬ` that
the number of heads is odd are independent for three fair coin tosses. -/
theorem indepSet_eventAtLeastTwoHeads_eventOddHeadCount :
    IndepSet eventAtLeastTwoHeads eventOddHeadCount threeCoinMeasure :=
  sorry

/-- `Exercise 8.2.4` (2). The event `𝒜` that at least two coins are heads and the event `𝒞` that
the third coin is heads are not independent for three fair coin tosses. -/
theorem not_indepSet_eventAtLeastTwoHeads_eventThirdCoinHeads :
    ¬ IndepSet eventAtLeastTwoHeads eventThirdCoinHeads threeCoinMeasure :=
  sorry

/-- `Exercise 8.2.4` (3). The event `ℬ` that the number of heads is odd and the event `𝒞` that
the third coin is heads are independent for three fair coin tosses. -/
theorem indepSet_eventOddHeadCount_eventThirdCoinHeads :
    IndepSet eventOddHeadCount eventThirdCoinHeads threeCoinMeasure :=
  sorry

end ProbabilityTheory
