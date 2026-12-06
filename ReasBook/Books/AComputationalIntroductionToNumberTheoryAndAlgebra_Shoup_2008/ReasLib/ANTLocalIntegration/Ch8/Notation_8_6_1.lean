/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup

/-!
# Notation 8.6.1: balls and bins

`Notation 8.6.1` fixes the balls-and-bins experiment used throughout §8.6. `I` is a finite set of
size `n > 0` labelling the balls, `S` a finite set of size `m > 0` of bins, and
`{X i}_{i ∈ I}` a family of random variables with `X i` uniformly distributed over `S`: the bin
into which ball `i` lands.

The data owner `BallsAndBins.Setup` is the reusable carrier and builds in the source's positivity
`n > 0`, `m > 0` as the instance fields `Setup.nonemptyI` and `Setup.nonemptyS` (types
`[Nonempty B.I]`, `[Nonempty B.S]`). The measurability of each `X i` is kept explicit where it is
used: the law `Measure.map (B.X i) B.P = uniformOn Set.univ` only refers to the distribution of a
measurable `X i`, so downstream statements carry `hmeas : ∀ i : B.I, Measurable (B.X i)` alongside
`B.IsUniform`.

The experiment is owned by `BallsAndBins.Setup`; the uniformity assumption is
`BallsAndBins.Setup.IsUniform B`, i.e. `∀ i, Measure.map (B.X i) B.P = uniformOn Set.univ`.
Pairwise or mutual independence of the family is a separate hypothesis supplied by later items
(`BallsAndBins.Setup.IsPairwiseIndependent`), so this entry is pure canonical reuse.

This is recorded canonically through the carrier `BallsAndBins.Setup Ω`, its projections
`Setup.I`, `Setup.S`, `Setup.X`, `Setup.P`, and the law predicate `Setup.IsUniform B`, i.e.
`∀ i, Measure.map (B.X i) B.P = uniformOn Set.univ`. The source's `n = |I|` and `m = |S|` are
`Fintype.card B.I` and `Fintype.card B.S`; the bridges `card_I_pos` and `card_S_pos` below record
that these cardinalities are positive for every setup.
-/

open MeasureTheory ProbabilityTheory

universe u

public section

variable {Ω : Type u} [MeasurableSpace Ω]

/-
Notation 8.6.1: the balls-and-bins experiment. The setup `B : BallsAndBins.Setup Ω` carries the
finite label set `B.I` of balls, the finite bin set `B.S` of bins, the family
`B.X : B.I → Ω → B.S` with `B.X i` the bin of ball `i`, and the probability measure `B.P`. The
source's sizes are `n = Fintype.card B.I` with `n > 0` from the field `Setup.nonemptyI` and
`m = Fintype.card B.S` with `m > 0` from the field `Setup.nonemptyS`. The hypothesis
`B.IsUniform` records that every `X i` is uniformly distributed over `S`; measurability of each
`X i` is the separate downstream hypothesis `hmeas : ∀ i : B.I, Measurable (B.X i)`.
-/
#check BallsAndBins.Setup
#check BallsAndBins.Setup.X
#check BallsAndBins.Setup.IsUniform
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.uniformOn_apply_finset

/-- The labels of balls form a set of positive size: `n > 0`. -/
theorem BallsAndBins.Setup.card_I_pos (B : BallsAndBins.Setup Ω) :
    0 < Fintype.card B.I := sorry

/-- The set of bins has positive size: `m > 0`. -/
theorem BallsAndBins.Setup.card_S_pos (B : BallsAndBins.Setup Ω) :
    0 < Fintype.card B.S := sorry

end
