/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_2_3_BitDraws
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-!
# Repeated independent uniform `n`-bit draws (§9.2)

The loop `repeat σ ← {0,1}^×n until σ = 0^×n` repeatedly draws a *fresh* word from
`{0,1}^×n`; in the source each draw is uniformly distributed on the `2^n` words and the draws
are mutually independent.  This module owns that family of draws as an ordinary
parameter record `RepeatedBitDraws`, bundled only to group the input data (sample space, round
family, measure, and the round laws), together with its specification lemmas.

No instance is registered for `RepeatedBitDraws`: the draw family, its uniformity and its
independence are explicit mathematical input, and consumers should pass them explicitly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

namespace ProbabilisticAlgorithm

/-- A family of independently uniform fresh `n`-bit draws over a fixed sample space `Ω` with
execution measure `P`: round `r` produces the word `draw ω r` and is distributed according to
`law r` (the uniform word law for the source's `σ ← {0,1}^×n`). -/
structure RepeatedBitDraws (Ω : Type u) [MeasurableSpace Ω] (n : ℕ) where
  /-- The execution probability measure. -/
  P : Measure Ω
  /-- The measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The word drawn by round `r` on the sample point `ω`. -/
  draw : Ω → ℕ → Fin n → Bool
  /-- The law of each round's draw; uniformly distributed on `{0,1}^×n` for the source loop. -/
  wordLaw : ∀ r, HasLaw (fun ω ↦ draw ω r) (uniformBitWordMeasure n) P
  /-- The round draws are jointly independent. -/
  indep : iIndepFun (fun r ω ↦ draw ω r) P

namespace RepeatedBitDraws

variable {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}

/-- Constructor for a family of fresh draws: given the measure `P`, its probability law, the
draw family, per-round uniform word laws, and joint independence, assemble the data record. -/
def ofDraws (P : Measure Ω) (isProbabilityMeasure : IsProbabilityMeasure P)
    (draw : Ω → ℕ → Fin n → Bool)
    (wordLaw : ∀ r, HasLaw (fun ω ↦ draw ω r) (uniformBitWordMeasure n) P)
    (indep : iIndepFun (fun r ω ↦ draw ω r) P) : RepeatedBitDraws Ω n where
  P := P
  isProbabilityMeasure := isProbabilityMeasure
  draw := draw
  wordLaw := wordLaw
  indep := indep

/-- Round `r` of a fresh-draw family is uniformly distributed on `{0,1}^×n`. -/
theorem uniform (d : RepeatedBitDraws Ω n) (r : ℕ) :
    HasLaw (fun ω ↦ d.draw ω r) (uniformBitWordMeasure n) d.P :=
  d.wordLaw r

/-- The rounds of a fresh-draw family are jointly independent. -/
theorem indep' (d : RepeatedBitDraws Ω n) : iIndepFun (fun r ω ↦ d.draw ω r) d.P :=
  d.indep

/-- The probability that a given round `r` draws the zero word `0^×n` is `2^{-n}`. -/
theorem zeroWordHitProb (d : RepeatedBitDraws Ω n) (r : ℕ) :
    d.P {ω | d.draw ω r = zeroBitWord n} = bitWordHitProb n :=
  uniformBitWord_event_zeroBitWord n (fun ω ↦ d.draw ω r) d.P (d.wordLaw r).map_eq

end RepeatedBitDraws

end ProbabilisticAlgorithm
