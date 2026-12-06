/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup

universe u

/-!
# Definition 8.6.1: the collision event of the balls-and-bins experiment

Suppose `n` balls are thrown into `m` bins. The reusable experiment of §8.6 is the setup
`BallsAndBins.Setup Ω`: a finite label set `I` of size `n > 0`, a finite set `S` of size `m > 0`
of bins, and a family `X : I → Ω → S` of random variables with each `X i` uniformly distributed
over `S`.

`Definition 8.6.1` introduces the event `𝒞` that a collision occurs: formally, the event that
`X i = X j` for some `i, j ∈ I` with `i ≠ j`. It also fixes the random variable
`M := max {N s : s ∈ S}`, where `N s := |{i ∈ I : X i = s}|` counts the balls landing in bin `s`;
these data owners live in `Ch8.Definition_8_6_1_Setup` and are re-exported here. The labelled
source-facing entry below states `𝒞` and its verbatim `X i = X j` reading, and the canonical
uniform-distribution anchors of the setup are checked at the end.
-/

open MeasureTheory ProbabilityTheory

public section

namespace BallsAndBins

variable {Ω : Type u} [MeasurableSpace Ω]

/-- `Definition 8.6.1`. We define `𝒞` to be the event that a collision occurs; formally, this is
the event that `X i = X j` for some `i, j ∈ I` with `i ≠ j`. The labelled source-facing bridge
identifies the concrete event `B.collision` with this reading. -/
theorem collision_iff (B : Setup Ω) (ω : Ω) :
    ω ∈ B.collision ↔ ∃ i j : B.I, i ≠ j ∧ B.X i ω = B.X j ω :=
  B.mem_collision_iff ω

/-
Canonical reuse. The uniformity of each coordinate `X i` over the finite bin set `S` is
Mathlib's `ProbabilityTheory.uniformOn Set.univ`, whose total mass is one
(`ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ`) and whose value on a finite event is
the cardinality ratio `#event / #S` (`ProbabilityTheory.uniformOn_apply_finset`).
-/
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
#check @ProbabilityTheory.uniformOn_apply_finset

end BallsAndBins
