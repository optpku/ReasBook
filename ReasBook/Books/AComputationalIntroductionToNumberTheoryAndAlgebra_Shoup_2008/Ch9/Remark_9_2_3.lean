/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_2_3_FirstHit

/-!
# The loop `repeat σ ← {0,1}^×n until σ = 0^×n` (§9.2)

Remark 9.2.3 records the second loop of Example 9.9, which repeatedly draws a fresh uniform
`n`-bit word `σ` until the zero word `0^×n` appears.  The draw law, the zero word, and the
first-hit index live in the sibling modules `Remark_9_2_3_BitDraws`,
`Remark_9_2_3_RepeatedBitDraws`, and `Remark_9_2_3_FirstHit`.

This module owns the loop's observable output `zeroWordLoop`, its positive iteration count
`zeroWordIterationCount`, the stopping rule, halting with probability one, and the geometric
law and expected value of the iteration count.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

namespace ProbabilisticAlgorithm

variable {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}

/-- Remark 9.2.3: the loop `repeat σ ← {0,1}^×n until σ = 0^×n`.  Round `r` draws the fresh
uniform `n`-bit word `d.draw ω r`, and the loop returns the word drawn at the first round
`zeroWordFirstHit n d ω` whose draw is the zero word `0^×n`. -/
noncomputable def zeroWordLoop (n : ℕ) (d : RepeatedBitDraws Ω n) (ω : Ω) : Fin n → Bool :=
  d.draw ω (zeroWordFirstHit n d ω)

/-- The positive iteration count of Remark 9.2.3's loop: on the hit event it is the number
`r + 1` of rounds performed up to and including the first-hit round `r = zeroWordFirstHit n d ω`.
Off the hit event, `zeroWordFirstHit` defaults to `0`, so the value is the default `1`; that
convention only matters on the null set where the zero word is never drawn, since
`zeroWordEverHit_prob_one` gives `d.P (zeroWordEverHit n d) = 1`. -/
noncomputable def zeroWordIterationCount (n : ℕ) (d : RepeatedBitDraws Ω n) (ω : Ω) : ℕ :=
  zeroWordFirstHit n d ω + 1

/-- The loop returns the word drawn at its first-hit round. -/
theorem zeroWordLoop_eq (n : ℕ) (d : RepeatedBitDraws Ω n) (ω : Ω) :
    zeroWordLoop n d ω = d.draw ω (zeroWordFirstHit n d ω) :=
  rfl

/-- The iteration count of the loop is the first-hit round plus one on the hit event. -/
theorem zeroWordIterationCount_eq (n : ℕ) (d : RepeatedBitDraws Ω n) {ω : Ω}
    (h_hit : ω ∈ zeroWordEverHit n d) :
    zeroWordIterationCount n d ω = zeroWordFirstHit n d ω + 1 :=
  sorry

/-- Remark 9.2.3: on the hit event, the loop returns the zero word `0^×n`. -/
theorem zeroWordLoop_stops_at_first_hit (n : ℕ) (d : RepeatedBitDraws Ω n) {ω : Ω}
    (hω : ω ∈ zeroWordEverHit n d) :
    zeroWordLoop n d ω = zeroBitWord n :=
  sorry

/-- Remark 9.2.3: on the hit event, every round before the first-hit round draws a nonzero word,
so the loop really repeats until `σ = 0^×n`. -/
theorem zeroWordLoop_earlier_nonzero (n : ℕ) (d : RepeatedBitDraws Ω n) {ω : Ω}
    (hω : ω ∈ zeroWordEverHit n d) :
    ∀ r < zeroWordFirstHit n d ω, d.draw ω r ≠ zeroBitWord n :=
  sorry

/-- The stopping test `σ = 0^×n` of Remark 9.2.3 succeeds at the first-hit round: the positive
iteration count of the loop is `i + 1` exactly when its first-hit draw passes `bitWordTest`. -/
theorem zeroWordIterationCount_succ_eq_iff (n : ℕ) (d : RepeatedBitDraws Ω n) {ω : Ω}
    (h_hit : ω ∈ zeroWordEverHit n d) (i : ℕ) :
    zeroWordIterationCount n d ω = i + 1 ↔
      bitWordTest n (d.draw ω i) = true ∧ ∀ j < i, d.draw ω j ≠ zeroBitWord n :=
  sorry

/-- The loop stops after exactly `k ≥ 1` rounds exactly when the first `k - 1` rounds draw a
nonzero word and round `k - 1` draws the zero word. -/
theorem zeroWordIterationCount_eq_iff (n : ℕ) (d : RepeatedBitDraws Ω n) {ω : Ω}
    (hω : ω ∈ zeroWordEverHit n d) {k : ℕ} (hk : 1 ≤ k) :
    zeroWordIterationCount n d ω = k ↔
      d.draw ω (k - 1) = zeroBitWord n ∧ ∀ r < k - 1, d.draw ω r ≠ zeroBitWord n :=
  sorry

/-- The halting bridge of Remark 9.2.3: on the halting set `zeroWordEverHit n d` the loop halts
with output the zero word `0^×n`.  The halting event is derived from the draw family, not assumed;
the statement is restricted to the hit event because off it `zeroWordFirstHit` defaults to `0` and
the drawn word there need not be `0^×n`. -/
theorem zeroWordLoop_eq_zeroBitWord (n : ℕ) (d : RepeatedBitDraws Ω n) {ω : Ω}
    (hω : ω ∈ zeroWordEverHit n d) :
    zeroWordLoop n d ω = zeroBitWord n :=
  sorry

/-- The loop `repeat σ ← {0,1}^×n until σ = 0^×n` halts with probability one: each fresh
uniform round draws the zero word with probability `2^{-n} > 0` and the rounds are independent. -/
theorem zeroWordLoop_haltsWithProbabilityOne (n : ℕ) (d : RepeatedBitDraws Ω n) :
    HaltsWithProbabilityOne d.P (zeroWordEverHit n d) :=
  sorry

/-- The distribution of the loop's iteration count is geometric with success probability
`2^{-n}`: for `k ≥ 1`, the probability of stopping after exactly `k` rounds is
`(2^{-n})^{k-1} - (2^{-n})^{k}`, the geometric tail difference of the `ℝ≥0∞` hit
probability `bitWordHitProb n`. -/
theorem zeroWordIterationCount_mass (n : ℕ) (d : RepeatedBitDraws Ω n) {k : ℕ}
    (hk : 1 ≤ k) :
    d.P {ω | zeroWordIterationCount n d ω = k} =
      (1 - bitWordHitProb n) ^ (k - 1) * bitWordHitProb n :=
  sorry

/-- The iteration count of the loop is almost surely finite, hence has finite `ℝ≥0∞` integral. -/
theorem zeroWordIterationCount_expected_ne_top (n : ℕ) (d : RepeatedBitDraws Ω n) :
    ∫⁻ ω, (zeroWordIterationCount n d ω : ℝ≥0∞) ∂d.P ≠ ⊤ :=
  sorry

/-- The expected number of iterations of the loop is the reciprocal `2^n` of the per-round
success probability `2^{-n}`, the reciprocal `(bitWordHitProb n)⁻¹` of the hit probability. -/
theorem zeroWordIterationCount_expected (n : ℕ) (d : RepeatedBitDraws Ω n) :
    ∫⁻ ω, (zeroWordIterationCount n d ω : ℝ≥0∞) ∂d.P = (bitWordHitProb n)⁻¹ :=
  sorry

end ProbabilisticAlgorithm
