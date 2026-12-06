/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_2_3_RepeatedBitDraws

/-!
# Hitting the zero word `0^×n` in fresh uniform `n`-bit draws (§9.2)

For a family of fresh independent uniform `n`-bit draws `RepeatedBitDraws Ω n`, the event that
some round draws the zero word `0^×n` has probability one, because each round succeeds with
probability `2^{-n} > 0` and the rounds are independent.

This module owns that fact together with the first-hit index `zeroWordFirstHit`.  The index is
the least round drawing `0^×n`, taken over the *derived* hit event, so no round ever has to
assume in advance that its draws succeed.  The probability-one statement records the genuine
halting fact of the `repeat σ ← {0,1}^×n until σ = 0^×n` loop.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

namespace ProbabilisticAlgorithm

variable {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}

/-- The event that some round of the draw family draws the zero word `0^×n`, i.e. the event
that the `repeat σ ← {0,1}^×n until σ = 0^×n` loop halts on `ω`.  Measurability of this
event is `zeroWordEverHit_measurable`. -/
def zeroWordEverHit (n : ℕ) (d : RepeatedBitDraws Ω n) : Set Ω :=
  {ω | ∃ r, d.draw ω r = zeroBitWord n}

/-- The hit indicator of round `s` on the sample point `ω`: whether round `s` draws the zero
word `0^×n`. -/
def zeroWordHitAt (n : ℕ) (d : RepeatedBitDraws Ω n) (s : ℕ) (ω : Ω) : Bool :=
  decide (d.draw ω s = zeroBitWord n)

/-- A round is a hit exactly when it draws the zero word: `zeroWordHitAt n d s ω = true ↔
d.draw ω s = 0^×n`. -/
theorem zeroWordHitAt_iff (d : RepeatedBitDraws Ω n) (s : ℕ) (ω : Ω) :
    zeroWordHitAt n d s ω = true ↔ d.draw ω s = zeroBitWord n :=
  sorry

/-- The first-hit index `zeroWordFirstHit n d ω` is the least round whose drawn `n`-bit word is
the zero word `0^×n`, the first termination test of the source loop: the generic least-hit index
`leastHit` applied to the hit indicator `zeroWordHitAt n d`.  When a zero word is never drawn it
is `0`, and `zeroWordEverHit_prob_one` shows that this happens with probability `0`. -/
noncomputable def zeroWordFirstHit (n : ℕ) (d : RepeatedBitDraws Ω n) (ω : Ω) : ℕ :=
  leastHit (zeroWordHitAt n d) ω

/-- Specification of the first-hit index on the hit event: the round `zeroWordFirstHit n d ω`
draws the zero word `0^×n`, and every earlier round draws a nonzero word. -/
theorem zeroWordFirstHit_spec (d : RepeatedBitDraws Ω n) {ω : Ω} (hω : ω ∈ zeroWordEverHit n d) :
    d.draw ω (zeroWordFirstHit n d ω) = zeroBitWord n ∧
      ∀ r < zeroWordFirstHit n d ω, d.draw ω r ≠ zeroBitWord n :=
  sorry

/-- On the hit event the first-hit index is a round that draws the zero word `0^×n`. -/
theorem zeroWordFirstHit_draw (d : RepeatedBitDraws Ω n) {ω : Ω} (hω : ω ∈ zeroWordEverHit n d) :
    d.draw ω (zeroWordFirstHit n d ω) = zeroBitWord n :=
  sorry

/-- Minimality of the first hit: every round that draws the zero word `0^×n` comes at or after
`zeroWordFirstHit n d ω`. -/
theorem zeroWordFirstHit_le (d : RepeatedBitDraws Ω n) {ω : Ω} {m : ℕ}
    (hm : d.draw ω m = zeroBitWord n) : zeroWordFirstHit n d ω ≤ m :=
  sorry

/-- The hit event `zeroWordEverHit n d` is the union of the round events
`{ω | d.draw ω r = 0^×n}`. -/
theorem zeroWordEverHit_eq_iUnion (d : RepeatedBitDraws Ω n) :
    zeroWordEverHit n d = ⋃ r, {ω | d.draw ω r = zeroBitWord n} :=
  sorry

/-- Fresh independent uniform `n`-bit draws hit the zero word `0^×n` with probability one:
`d.P (zeroWordEverHit n d) = 1`.  Each round hits with probability `2^{-n} > 0` and the rounds
are independent, so the probability of missing the first `m` rounds is `(1 - 2^{-n})^m`, which
tends to `0` with `m`. -/
theorem zeroWordEverHit_prob_one (d : RepeatedBitDraws Ω n) :
    d.P (zeroWordEverHit n d) = 1 :=
  sorry

/-- The hit event is measurable, being the countable union of the measurable round events
`{ω | d.draw ω r = 0^×n}`. -/
theorem zeroWordEverHit_measurable (d : RepeatedBitDraws Ω n) :
    MeasurableSet (zeroWordEverHit n d) :=
  sorry

end ProbabilisticAlgorithm
