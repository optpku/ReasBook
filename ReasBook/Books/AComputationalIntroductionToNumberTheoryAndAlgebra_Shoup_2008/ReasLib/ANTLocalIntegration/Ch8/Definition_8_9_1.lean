/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_9_1_Randomness

/-!
# Measures of randomness (Definition 8.9.1)

For a random variable `X` taking values in a finite set `S` of size `m`, the book defines three
*measures of randomness*: the collision probability `∑ s, P[X = s] ^ 2`, the guessing probability
`max {P[X = s] : s ∈ S}`, and the distance from uniform `2⁻¹ * ∑ s, |P[X = s] - 1 / m|`.

All three depend only on the law of `X`, so the reusable owners live at the `PMF S` layer in
`Ch8.Definition_8_9_1_Randomness`: clause (1) reuses the existing `PMF.selfCollision`, while clauses
(2) and (3) are the new `PMF.guessingProbability` and `PMF.distanceFromUniform`. The declarations
below are the thin source-facing bridges recording the book formulas against those owners.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- Definition 8.9.1 (1): the collision probability of a random variable `X` with law `p` on a
finite set `S` is the sum of squared point masses `∑ s, P[X = s] ^ 2`, read here against the
canonical owner `PMF.selfCollision`. -/
theorem collisionProbability_eq_selfCollision [Fintype S] (p : PMF S) :
    ∑ s, (p s).toReal ^ 2 = (p.selfCollision).toReal :=
  sorry

/-- Definition 8.9.1 (2): the guessing probability of a random variable `X` with law `p` on a finite
set `S` is the largest point mass `max {P[X = s] : s ∈ S}`, read here against the owner
`PMF.guessingProbability`. -/
theorem guessingProbability_eq_max [Fintype S] (p : PMF S) :
    p.guessingProbability = (Finset.univ.sup p).toReal :=
  sorry

/-- Definition 8.9.1 (3): the distance of a random variable `X` with law `p` on a finite set `S` of
size `m` from uniform is `2⁻¹ * ∑ s, |P[X = s] - 1 / m|`, read here against the owner
`PMF.distanceFromUniform`. -/
theorem distanceFromUniform_eq_half_sum_abs [Fintype S] (p : PMF S) :
    p.distanceFromUniform = 2⁻¹ * ∑ s, |(p s).toReal - (Fintype.card S : ℝ)⁻¹| :=
  sorry

end PMF

end ProbabilityTheory
