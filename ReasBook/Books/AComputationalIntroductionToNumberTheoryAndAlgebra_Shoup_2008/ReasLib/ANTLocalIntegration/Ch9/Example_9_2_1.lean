/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Example_9_2_1_HaltingWord

/-!
# Example 9.2.1: the halting-string sample space (§9.1.1)

The source motivates the distribution of a probabilistic algorithm by the sample space of bit
strings `ω = 0^n 1`, each carrying probability `2^{-|ω|}`, where `|ω|` is the length of `ω`.

The concrete encoding `haltingString`, the point masses `haltingWeight` and the halting measure are
owned by `Ch9.Example_9_2_1_HaltingString`; the sample-space view `HaltingWord` together with its
membership and reindexing API by `Ch9.Example_9_2_1_HaltingWord`. This file states the source
description atomically: underlying set and point mass, and the total mass of that bit-string law.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace ProbabilisticAlgorithm

/-- Example 9.2.1 (1): the sample space is the set `HaltingWord` of all bit strings `ω` consisting
of zero or more `0` bits followed by a single `1` bit, i.e. `ω = 0^n 1` for some `n`. -/
theorem haltingWord_shape (w : List Bool) : w ∈ HaltingWord ↔ ∃ n, w = haltingString n :=
  sorry

/-- Example 9.2.1 (2): to each halting string `ω = 0^n 1` the source assigns the probability
`2^{-|ω|}`, where `|ω| = n + 1` is the length of `ω`. -/
theorem haltingWord_mass (n : ℕ) :
    haltingWeight n = (2 : ℝ≥0∞) ^ (-((haltingString n).length : ℤ)) :=
  sorry

/-- Example 9.2.1 (3): the total mass of the sample space under the law `ω ↦ 2^{-|ω|}` is one. -/
theorem haltingWord_totalMass :
    (∑' w : List Bool, HaltingWord.indicator
        (fun v ↦ (2 : ℝ≥0∞) ^ (-((v.length : ℤ)))) w) = 1 :=
  sorry

end ProbabilisticAlgorithm

end
