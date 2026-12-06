/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Example_9_2_1_HaltingString

/-!
# Halting words `HaltingWord` of Example 9.2.1

The source's halting sample space is the set of bit strings of the special form `ω = 0^n 1`
(zero or more `0` bits followed by one `1` bit). The concrete encoding `haltingString` and the
point masses `2^{-|ω|}` are owned by `Ch9.Example_9_2_1_HaltingString`; this module adds the
sample-space view `HaltingWord : Set (List Bool)` together with its membership, injectivity and
`|ω|`-mass API.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace ProbabilisticAlgorithm

/-- The halting sample space of Example 9.2.1: the set of bit strings `ω = 0^n 1` with `n` leading
`0` bits followed by a single `1` bit, i.e. the range of `haltingString`. -/
def HaltingWord : Set (List Bool) := Set.range haltingString

/-- Membership in the halting sample space: `w ∈ HaltingWord` exactly when `w = 0^n 1` for some
number `n` of leading zeros. -/
theorem HaltingWord.mem_iff (w : List Bool) : w ∈ HaltingWord ↔ ∃ n, w = haltingString n :=
  sorry

/-- The halting string `0^n 1` belongs to the halting sample space. -/
theorem haltingString_mem_HaltingWord (n : ℕ) : haltingString n ∈ HaltingWord :=
  sorry

/-- The index of a halting word is unique: equal halting strings have the same number of leading
zeros, so membership in `HaltingWord` has a unique decoding index. -/
theorem HaltingWord.eq_haltingString {m n : ℕ} (h : haltingString m = haltingString n) : m = n :=
  sorry

/-- The mass `2^{-|ω|}` of the halting word `ω = 0^n 1` in terms of the word length `|ω|`. -/
theorem HaltingWord.mass_eq_two_pow_neg_length (n : ℕ) :
    haltingWeight n = (2 : ℝ≥0∞) ^ (-(((haltingString n).length : ℤ))) :=
  sorry

open Classical in
/-- Reindexing bridge: the total mass of a set `H` of bit strings under the law `ω ↦ 2^{-|ω|}`
equals the sum over the halting indices `n` whose word `0^n 1` lies in `H`. -/
theorem haltingWord_tsum_indicator (H : Set (List Bool)) :
    (∑' w : List Bool,
        H.indicator (fun v ↦ (2 : ℝ≥0∞) ^ (-((v.length : ℤ)))) w) =
      ∑' n : ℕ, if haltingString n ∈ H then haltingWeight n else 0 :=
  sorry

end ProbabilisticAlgorithm

end
