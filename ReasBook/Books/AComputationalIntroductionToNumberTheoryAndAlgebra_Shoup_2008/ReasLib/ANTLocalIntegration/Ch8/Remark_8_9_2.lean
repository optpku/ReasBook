/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_9_1_Randomness
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_4_Collision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1

/-!
# Collision and guessing probabilities are close to `1 / m` for small `δ`

The supplied locator `Remark 8.9.2` does not resolve to a printed remark caption of the source;
the verbatim passage at this position in §8.9 reads: "While the above theorem implies that `β` and
`γ` are close to `1 / m` when `δ` is small, the following theorem provides a converse". Here `β` is
the collision probability, `γ` the guessing probability, `δ` the distance from uniform on a value
set `S` of size `m`, as in Definition 8.9.1.

The preceding Theorem 8.35 states `γ ^ 2 ≤ β ≤ γ ≤ 1 / m + δ` together with `β ≥ 1 / m`; the two
inequalities `|β - 1 / m| ≤ δ` and `|γ - 1 / m| ≤ δ` are their immediate consequences, and they are
the quantitative content of "close to `1 / m` when `δ` is small". This file records exactly those
two bridges, with "`δ` is small" made explicit as `δ ≤ ε`. The following Theorem 8.36 (the converse
bound `δ ≤ 2⁻¹ * sqrt (m * β - 1)`) is a separate item and is not restated here.

Everything is law level: `β`, `γ` and `δ` depend only on the law of the random variable, so the
ambient object is a `PMF S` on a finite type `S`, with `PMF.selfCollision` (read in `ℝ` via
`PMF.selfCollision_toReal`), `PMF.guessingProbability` and `PMF.distanceFromUniform`.
-/

open ProbabilityTheory

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- Remark 8.9.2 (1): if the distance `δ` of a probability mass function `p` on a finite value set
`S` of size `m` from the uniform law is small, `δ ≤ ε`, then its collision probability `β` is close
to `1 / m`, namely `|β - 1 / m| ≤ ε`. -/
theorem collisionProbability_close_to_uniform [Fintype S] [Nonempty S] (p : PMF S) (ε : ℝ)
    (hδ : p.distanceFromUniform ≤ ε) :
    |(p.selfCollision).toReal - (Fintype.card S : ℝ)⁻¹| ≤ ε :=
  sorry

/-- Remark 8.9.2 (2): if the distance `δ` of a probability mass function `p` on a finite value set
`S` of size `m` from the uniform law is small, `δ ≤ ε`, then its guessing probability `γ` is close
to `1 / m`, namely `|γ - 1 / m| ≤ ε`. -/
theorem guessingProbability_close_to_uniform [Fintype S] [Nonempty S] (p : PMF S) (ε : ℝ)
    (hδ : p.distanceFromUniform ≤ ε) :
    |p.guessingProbability - (Fintype.card S : ℝ)⁻¹| ≤ ε :=
  sorry

end PMF

end ProbabilityTheory
