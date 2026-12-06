/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_2_MaxLoad

/-!
# Definition 8.6.2: the bin count `N s` and the maximum load `M`

Suppose `n` balls are thrown into `m` bins, modelled by the reusable experiment
`BallsAndBins.Setup Ω` of §8.6: a finite label set `I` of size `n > 0`, a finite set `S` of size
`m > 0` of bins, and a family `X : I → Ω → S` of random variables, together with the uniformity
predicate `Setup.IsUniform` (not required for these definitions).

`Definition 8.6.2` introduces the two derived quantities studied throughout the section:

* `N s`, the number of balls that land in bin `s`, defined by `N s := |{i ∈ I : X i = s}|`;
* `M`, the maximum number of balls in any one bin, defined by `M := max {N s : s ∈ S}`.

Both are concrete data (`ℕ`-valued functions of the sample point `ω`) and are owned by the reusable
foundation module `Ch8.Definition_8_6_1_Setup` as `Setup.bin` and `Setup.maxBin`, with the extremal
specification API in `Ch8.Definition_8_6_2_MaxLoad`. The labelled source-facing declarations below
are thin bridges identifying those owners with the verbatim source readings; the trailing block
records the canonical Mathlib `Finset` API used to state them.
-/

open MeasureTheory ProbabilityTheory

public section

namespace BallsAndBins

variable {Ω : Type u} [MeasurableSpace Ω]

/-- `Definition 8.6.2 (1)`. For each bin `s ∈ S`, `N s` is the number of balls that land in bin `s`,
formally `N s := |{i ∈ I : X i = s}|`. The labelled bridge identifies the concrete count
`B.bin s` with this source reading. -/
theorem bin_definition_8_6_2 (B : Setup Ω) (s : B.S) (ω : Ω) :
    B.bin s ω = ((Finset.univ : Finset B.I).filter (fun i ↦ B.X i ω = s)).card := sorry

/-- `Definition 8.6.2 (2)`. `M` is the random variable that measures the maximum number of balls in
any one bin, formally `M := max {N s : s ∈ S}`. The labelled bridge identifies the concrete
maximum load `B.maxBin` with the supremum `(Finset.univ : Finset B.S).sup (fun s ↦ B.bin s ω)` of
the bin counts over the finite bin set `S`. -/
theorem maxBin_definition_8_6_2 (B : Setup Ω) (ω : Ω) :
    B.maxBin ω = (Finset.univ : Finset B.S).sup (fun s ↦ B.bin s ω) := sorry

/-- `Definition 8.6.2 (2)`, extremal reading. Because `S` is nonempty (`m > 0`), the maximum load
`M = max {N s : s ∈ S}` is attained at some bin and dominates every bin count: there is `s ∈ S`
with `M ω = N s ω`, and `N s ω ≤ M ω` for all `s ∈ S`. -/
theorem maxBin_definition_8_6_2_attained (B : Setup Ω) [Nonempty B.S] (ω : Ω) :
    (∃ s : B.S, B.maxBin ω = B.bin s ω) ∧ ∀ s : B.S, B.bin s ω ≤ B.maxBin ω := sorry

end BallsAndBins

/-
Definition 8.6.2 canonical reuse. The definitions of `N s` and `M` are finite cardinalities and
finite suprema over the bins, owned by Mathlib's `Finset` API:
`Finset.filter` records the set `{i ∈ I : X i = s}` whose `Finset.card` is `N s`; `Finset.sup`
computes the finite supremum `max {N s : s ∈ S}`, with `Finset.sup_le_iff` and `Finset.le_sup`
giving the extremal bounds; and `Finset.max'` is the nonempty-`Finset` maximum that agrees with
`Finset.sup` on `ℕ` (`Finset.sup'_eq_sup`).
-/
#check @Finset.filter
#check @Finset.card
#check @Finset.sup
#check @Finset.sup_le_iff
#check @Finset.le_sup
#check @Finset.max'
#check @Finset.sup'_eq_sup
