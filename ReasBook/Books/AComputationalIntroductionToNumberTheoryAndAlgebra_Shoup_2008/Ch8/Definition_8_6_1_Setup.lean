/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

/-!
# The balls-and-bins experiment

The reusable setup owner for §8.6 (balls and bins): a finite index set `I` of balls, a finite set
`S` of bins, and a family of random variables `X : I → Ω → S` recording the bin `X i` into which
ball `i` lands. The source fixes this experiment once and then studies two derived quantities
throughout the section:

* the *collision event* `𝒞`, that `X i = X j` for some distinct `i, j ∈ I`;
* the bin count `N s`, the number of balls landing in bin `s`, and `M = max {N s : s ∈ S}`.

Each coordinate `X i` is uniformly distributed over the finite set `S`; this is recorded by the
predicate `IsUniform`. The independence assumptions (pairwise or mutual) used by Theorems 8.25–8.29
are kept separate from the setup, so downstream statements can choose their exact hypothesis
strength. The collision event and the counts are concrete data (`Set Ω` and `ℕ`-valued), not
proof obligations, and the only deferred content is the `Prop`-valued probability law of the
structure and the companion specification lemmas.
-/

open MeasureTheory ProbabilityTheory

public section

universe u v

namespace BallsAndBins

/-- The data of the balls-and-bins experiment of §8.6. A finite label set `I` of size `n > 0`
indexes the balls, a finite set `S` of size `m > 0` is the set of bins, the family
`X : I → Ω → S` records that ball `i` lands in bin `X i`, and `P` is a probability measure on the
sample space `Ω`. The setup is carried by the ambient instances `[MeasurableSpace Ω]`,
`[MeasurableSpace S]`, `[Fintype I]`, `[DecidableEq I]`, `[Nonempty I]`, `[Fintype S]`,
`[DecidableEq S]`, `[Nonempty S]`, so both `n > 0` and `m > 0` hold for every setup. -/
structure Setup (Ω : Type u) [MeasurableSpace Ω] where
  /-- The finite label set `I` of balls. -/
  I : Type v
  /-- The finite set `S` of bins. -/
  S : Type v
  [measurableSpaceS : MeasurableSpace S]
  [fintypeI : Fintype I]
  [decEqI : DecidableEq I]
  [fintypeS : Fintype S]
  [decEqS : DecidableEq S]
  /-- The label set of balls is nonempty, i.e. `n > 0`. -/
  [nonemptyI : Nonempty I]
  /-- The set of bins is nonempty, i.e. `m > 0`. -/
  [nonemptyS : Nonempty S]
  /-- The random variable family `{X i}`: `X i ω` is the bin into which ball `i` lands. -/
  X : I → Ω → S
  /-- The probability measure `P` on the sample space. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P

attribute [instance] Setup.measurableSpaceS Setup.fintypeI Setup.decEqI Setup.fintypeS Setup.decEqS
  Setup.nonemptyI Setup.nonemptyS

namespace Setup

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The collision event `𝒞` of §8.6: the event that `X i = X j` for some `i, j ∈ I` with
`i ≠ j`, i.e. that two distinct balls land in the same bin. -/
def collision (B : Setup Ω) : Set Ω :=
  {ω | ∃ i j : B.I, i ≠ j ∧ B.X i ω = B.X j ω}

/-- The number `N s` of balls that land in bin `s`: the cardinality of `{i ∈ I : X i = s}`. -/
def bin (B : Setup Ω) (s : B.S) (ω : Ω) : ℕ :=
  ((Finset.univ : Finset B.I).filter (fun i ↦ B.X i ω = s)).card

/-- The random variable `M := max {N s : s ∈ S}`, the maximum number of balls in any one bin. -/
def maxBin (B : Setup Ω) (ω : Ω) : ℕ :=
  ((Finset.univ : Finset B.S).image (fun s ↦ B.bin s ω)).sup id

/-- Each coordinate `X i` is uniformly distributed over the bin set `S`. This is the standing
assumption of §8.6, kept as an explicit `Prop`-valued predicate so that downstream statements can
distinguish it from the independence hypotheses of Theorems 8.25–8.29. -/
def IsUniform (B : Setup Ω) : Prop :=
  ∀ i : B.I, Measure.map (B.X i) B.P = uniformOn (Set.univ : Set B.S)

/-- Specification of `collision`: membership in `𝒞` is exactly the source's condition
`X i = X j` for some `i, j ∈ I` with `i ≠ j`. -/
theorem mem_collision_iff (B : Setup Ω) (ω : Ω) :
    ω ∈ B.collision ↔ ∃ i j : B.I, i ≠ j ∧ B.X i ω = B.X j ω := sorry

/-- Normal form of the collision event as a union over ordered pairs of distinct indices,
`𝒞 = ⋃ i, ⋃ (j ≠ i), {ω | X i ω = X j ω}`. This is the form used to apply Boole's inequality in
Theorem 8.26. -/
theorem collision_eq_iUnion (B : Setup Ω) :
    B.collision = ⋃ i : B.I, ⋃ j : {j : B.I // j ≠ i},
      {ω | B.X i ω = B.X j.1 ω} := sorry

/-- Membership specification for the bin count `N s`: a ball `i` is counted in bin `s` exactly
when `X i = s`. -/
theorem mem_bin (B : Setup Ω) (s : B.S) (ω : Ω) (i : B.I) :
    i ∈ (Finset.univ : Finset B.I).filter (fun i ↦ B.X i ω = s) ↔ B.X i ω = s := sorry

/-- `N s` is the cardinality `|{i ∈ I : X i = s}|` of the set of balls landing in bin `s`. -/
theorem bin_card (B : Setup Ω) (s : B.S) (ω : Ω) :
    B.bin s ω = ((Finset.univ : Finset B.I).filter (fun i ↦ B.X i ω = s)).card := sorry

/-- Every bin count is bounded by the number of balls: `N s ≤ n = |I|`. -/
theorem bin_le_card (B : Setup Ω) (s : B.S) (ω : Ω) : B.bin s ω ≤ Fintype.card B.I := sorry

/-- The collision event is the complement of the event that the balls occupy pairwise distinct
bins, i.e. that the family `X · ω` is injective on `I`. This is the finite pigeonhole bridge used
in the analyses of §8.6. -/
theorem collision_iff_not_injective (B : Setup Ω) (ω : Ω) :
    ω ∈ B.collision ↔ ¬ Function.Injective (fun i : B.I ↦ B.X i ω) := sorry

end Setup

end BallsAndBins
