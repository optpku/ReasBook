/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_2_1_HaltsAlmostSurely

/-!
# Bit words, the zero word, and the zero-word test (§9.2)

Primitive data for the `n`-bit words `{0,1}^×n` of the source: the uniformly drawn word lives
in the function type `Fin n → Bool`, the zero word `0^×n` is the constant `false` word, and the
stopping test of a `repeat ... until σ = 0^×n` loop is equality with that zero word.

The per-round hit probability of the zero word is `2^{-n} = (Fintype.card (Fin n → Bool))⁻¹`,
recorded by `bitWordHitProb` together with the uniform-law bridges
`uniformBitWord_apply_zeroBitWord` and `uniformBitWord_event_zeroBitWord`.

The first-hit index `firstBitWordHit` of a draw family `draw : Ω → ℕ → Fin n → Bool` is the
least iteration that draws the zero word, exposed through `firstBitWordHit_spec`; the raw
`Nat.find` witness is never part of the public surface.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

namespace ProbabilisticAlgorithm

/-- The zero word `0^×n` of `{0,1}^×n`, the `n`-bit string all of whose coordinates are
`false`. -/
def zeroBitWord (n : ℕ) : Fin n → Bool :=
  fun _ ↦ false

/-- Every coordinate of the zero word is `false`, `zeroBitWord n j = false`. -/
theorem zeroBitWord_apply (n : ℕ) (j : Fin n) : zeroBitWord n j = false :=
  rfl

/-- A word of `{0,1}^×n` is the zero word `0^×n` exactly when all of its coordinates are
`false`. -/
theorem eq_zeroBitWord_iff {n : ℕ} {w : Fin n → Bool} :
    w = zeroBitWord n ↔ ∀ j, w j = false :=
  sorry

/-- The stopping test `σ = 0^×n` of the loop: a word is accepted exactly when it is the zero
word `0^×n`. -/
def bitWordTest (n : ℕ) (w : Fin n → Bool) : Bool :=
  decide (w = zeroBitWord n)

/-- The zero-word test accepts exactly the zero word: `bitWordTest n w = true ↔ w = 0^×n`. -/
theorem bitWordTest_iff (n : ℕ) (w : Fin n → Bool) :
    bitWordTest n w = true ↔ w = zeroBitWord n :=
  sorry

/-- The first-hit iteration of a draw family: the least `r` with `draw ω r = 0^×n`.  Totality
is supplied by the explicit per-sample success hypothesis `h ω : ∃ r, draw ω r = 0^×n`. -/
noncomputable def firstBitWordHit {Ω : Type u} (n : ℕ) (draw : Ω → ℕ → Fin n → Bool) (ω : Ω)
    (h : ∃ r, draw ω r = zeroBitWord n) : ℕ :=
  Nat.find h

/-- Specification of the first-hit iteration: `firstBitWordHit n draw ω h` draws the zero word,
and every earlier iteration draws a nonzero word. -/
theorem firstBitWordHit_spec {Ω : Type u} (n : ℕ) (draw : Ω → ℕ → Fin n → Bool) (ω : Ω)
    (h : ∃ r, draw ω r = zeroBitWord n) :
    draw ω (firstBitWordHit n draw ω h) = zeroBitWord n ∧
      ∀ r < firstBitWordHit n draw ω h, draw ω r ≠ zeroBitWord n :=
  sorry

/-- Minimality of the first hit: any iteration that draws the zero word is at least
`firstBitWordHit n draw ω h`. -/
theorem firstBitWordHit_le {Ω : Type u} (n : ℕ) (draw : Ω → ℕ → Fin n → Bool) (ω : Ω)
    (h : ∃ r, draw ω r = zeroBitWord n) {m : ℕ} (hm : draw ω m = zeroBitWord n) :
    firstBitWordHit n draw ω h ≤ m :=
  sorry

/-- The positive iteration count `firstBitWordHit n draw ω h + 1` of the `repeat ... until`
loop is `i + 1` exactly when the draw at the first hit is the zero word. -/
theorem firstBitWordHit_succ_eq_iff {Ω : Type u} (n : ℕ) (draw : Ω → ℕ → Fin n → Bool) (ω : Ω)
    (h : ∃ r, draw ω r = zeroBitWord n) (i : ℕ) :
    firstBitWordHit n draw ω h + 1 = i + 1 ↔
      bitWordTest n (draw ω (firstBitWordHit n draw ω h)) = true :=
  sorry

/-- The least round `r` at which a round predicate `hit : ℕ → Ω → Bool` holds on `ω`, computed by
`Nat.find` under classical decidability.  Off the event "some round satisfies `hit`" it takes the
default value `0`. -/
noncomputable def leastHit {Ω : Type u} (hit : ℕ → Ω → Bool) (ω : Ω) : ℕ :=
  open Classical in
  if h : ∃ r, hit r ω = true then Nat.find h else 0

/-- On the event "some round satisfies `hit`", `leastHit hit ω` is a round satisfying `hit`, and
no earlier round does. -/
theorem leastHit_spec {Ω : Type u} (hit : ℕ → Ω → Bool) (ω : Ω)
    (hω : ∃ r, hit r ω = true) :
    hit (leastHit hit ω) ω = true ∧ ∀ r < leastHit hit ω, hit r ω ≠ true :=
  sorry

/-- Minimality of `leastHit`: any round satisfying `hit` is at least `leastHit hit ω`. -/
theorem leastHit_le {Ω : Type u} (hit : ℕ → Ω → Bool) (ω : Ω) {m : ℕ}
    (hm : hit m ω = true) : leastHit hit ω ≤ m :=
  sorry

/-- The uniform `n`-bit word law, the measure of `PMF.uniformOfFintype (Fin n → Bool)`. -/
noncomputable abbrev uniformBitWordMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  (PMF.uniformOfFintype (Fin n → Bool)).toMeasure

/-- The probability `2^{-n}` that a uniformly random `n`-bit word is the zero word `0^×n`,
expressed through the cardinality of `{0,1}^×n`. -/
noncomputable def bitWordHitProb (n : ℕ) : ℝ≥0∞ :=
  ((Fintype.card (Fin n → Bool) : ℝ≥0∞))⁻¹

/-- Explicit power form of the zero-word hit probability: `2^{-n}` as an element of
`ℝ≥0∞`. -/
theorem bitWordHitProb_eq (n : ℕ) : bitWordHitProb n = ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ))) :=
  sorry

/-- The uniform mass of the zero word is the per-round hit probability:
`PMF.uniformOfFintype (Fin n → Bool) (0^×n) = bitWordHitProb n`. -/
theorem uniformBitWord_apply_zeroBitWord (n : ℕ) :
    (PMF.uniformOfFintype (Fin n → Bool)) (zeroBitWord n) = bitWordHitProb n :=
  sorry

/-- Under a random `n`-bit draw `ξ` with the uniform law, the event that `ξ` is the zero word
`0^×n` has probability `bitWordHitProb n`. -/
theorem uniformBitWord_event_zeroBitWord {Ω : Type u} [MeasurableSpace Ω] (n : ℕ)
    (ξ : Ω → Fin n → Bool) (P : Measure Ω)
    (hξ : P.map ξ = uniformBitWordMeasure n) :
    P {ω | ξ ω = zeroBitWord n} = bitWordHitProb n :=
  sorry

end ProbabilisticAlgorithm
