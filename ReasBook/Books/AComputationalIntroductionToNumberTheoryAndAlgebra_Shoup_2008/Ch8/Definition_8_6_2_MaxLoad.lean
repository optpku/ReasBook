/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup

/-!
# The bin count `N s` and the maximum load `M` of the balls-and-bins experiment

Reusable specification API for the two derived quantities of `Definition 8.6.2` in §8.6 (balls and
bins), which are owned as concrete data by `Ch8.Definition_8_6_1_Setup`:

* `Setup.bin B s ω = N s = |{i ∈ I : X i = s}|`, the number of balls landing in bin `s`;
* `Setup.maxBin B ω = M = max {N s : s ∈ S}`, the maximum number of balls in any one bin.

These declarations expose `maxBin` as the finite supremum of the bin counts and, on the nonempty bin
set of the source (`m > 0`), as an attained maximum. They are stated over the ambient setup only and
are meant to be imported directly by the downstream statements of §8.6.
-/

open MeasureTheory ProbabilityTheory

public section

namespace BallsAndBins

namespace Setup

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Specification of the maximum load: `M = max {N s : s ∈ S}` is the finite supremum of the bin
counts over the bin set `S`. -/
theorem maxBin_eq_sup (B : Setup Ω) (ω : Ω) :
    B.maxBin ω = (Finset.univ : Finset B.S).sup (fun s ↦ B.bin s ω) := sorry

/-- On the nonempty bin set of the source (`m > 0`), the maximum load is attained and dominates
every bin count: `M = max {N s : s ∈ S}` is achieved at some bin `s ∈ S`, and `N s ≤ M` for every
`s ∈ S`. -/
theorem maxBin_spec (B : Setup Ω) [Nonempty B.S] (ω : Ω) :
    (∃ s : B.S, B.maxBin ω = B.bin s ω) ∧ ∀ s : B.S, B.bin s ω ≤ B.maxBin ω := sorry

/-- Every bin count is a lower bound of the maximum load: `N s ≤ M` for all `s ∈ S`. -/
theorem bin_le_maxBin (B : Setup Ω) (s : B.S) (ω : Ω) : B.bin s ω ≤ B.maxBin ω := sorry

/-- The maximum load is bounded by the total number of balls: `M ≤ n = |I|`. -/
theorem maxBin_le_card (B : Setup Ω) (ω : Ω) : B.maxBin ω ≤ Fintype.card B.I := sorry

end Setup

end BallsAndBins
