/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_9_1_Randomness
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1
public import Mathlib.Probability.Distributions.Uniform

/-!
# Measures of randomness: collision, guessing, and distance from uniform

The source statement (Theorem 8.35 in §8.9, item label `Theorem 8.9.1`) compares the three measures
of randomness of a law `p` on a finite value set `S` of size `m > 0`:

* the collision probability `β = ∑ s, p s ^ 2`, read as the real-valued
  `PMF.collisionProbability`, a real view of the canonical owner `PMF.selfCollision`;
* the guessing probability `γ = max s, p s`, owned by `PMF.guessingProbability`;
* the distance from uniform `δ = 2⁻¹ * ∑ s, |p s - 1 / m|`, owned by
  `PMF.distanceFromUniform`.

The source says `X` takes values in `S`; this is captured by the law `p : PMF S` of `X`, since all
three quantities depend only on the law. The assertions are `β ≥ 1 / m` and
`γ ^ 2 ≤ β ≤ γ ≤ 1 / m + δ`; the two-sided chain is split into the atomic clauses
(2), (3), (4).
The companion `PMF.distanceFromUniform_eq_statisticalDistance_uniform` records the source's
reading of `δ` as the statistical distance `Δ[p; uniform]` of `p` from the uniform law.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- `PMF.collisionProbability p` is the collision probability `β = ∑ s, (p s) ^ 2` of a
probability mass function `p` on a finite type `S` of size `m`, read in `ℝ`: the real-valued
view of the canonical owner `PMF.selfCollision`. -/
noncomputable def collisionProbability [Fintype S] (p : PMF S) : ℝ :=
  (p.selfCollision).toReal

/-- Defining equation for `PMF.collisionProbability`: it is the real reading
`(p.selfCollision).toReal` of the canonical collision owner. -/
theorem collisionProbability_def [Fintype S] (p : PMF S) :
    p.collisionProbability = (p.selfCollision).toReal :=
  sorry

/-- The collision probability is the sum of squared point masses, `β = ∑ s, (p s) ^ 2`, the
source's defining formula for `β`. -/
theorem collisionProbability_eq_sum_sq [Fintype S] (p : PMF S) :
    p.collisionProbability = ∑ s, (p s).toReal ^ 2 :=
  sorry

/-- Theorem 8.9.1 (1), source numbering Theorem 8.35 (i): for a law `p` on a finite value set `S` of
size `m > 0`, the collision probability satisfies `β ≥ 1 / m`. -/
theorem collisionProbability_ge_inv_card [Fintype S] (hS : 0 < Fintype.card S) (p : PMF S) :
    (Fintype.card S : ℝ)⁻¹ ≤ p.collisionProbability :=
  sorry

/-- Theorem 8.9.1 (2), source numbering Theorem 8.35 (ii): the square of the guessing probability is
at most the collision probability, `γ ^ 2 ≤ β`. -/
theorem guessingProbability_sq_le_collisionProbability [Fintype S] (p : PMF S) :
    p.guessingProbability ^ 2 ≤ p.collisionProbability :=
  sorry

/-- Theorem 8.9.1 (3), source numbering Theorem 8.35 (ii): the collision probability is at most the
guessing probability, `β ≤ γ`. -/
theorem collisionProbability_le_guessingProbability [Fintype S] (p : PMF S) :
    p.collisionProbability ≤ p.guessingProbability :=
  sorry

/-- Theorem 8.9.1 (4), source numbering Theorem 8.35 (ii): the guessing probability is at most
`1 / m + δ`, where `1 / m` is the uniform mass and `δ` is the distance from uniform. -/
theorem guessingProbability_le_inv_card_add_distanceFromUniform [Fintype S]
    (hS : 0 < Fintype.card S) (p : PMF S) :
    p.guessingProbability ≤ (Fintype.card S : ℝ)⁻¹ + p.distanceFromUniform :=
  sorry

/-- The distance from uniform of `p` is the statistical distance `Δ[p; uniform]` of `p` from the
uniform law on `S`: `δ = Δ[p; uniform]`, recorded under the Exercise 8.9.1 bridge name. -/
theorem distanceFromUniform_eq_statisticalDistance_uniform [Fintype S] [Nonempty S]
    (p : PMF S) :
    p.distanceFromUniform = p.statisticalDistance (PMF.uniformOfFintype S) :=
  sorry

/-- The collision probability of the uniform law on a finite type `S` of size `m > 0` equals
`1 / m`, showing attainment in Theorem 8.9.1 (1). -/
theorem collisionProbability_uniform [Fintype S] [Nonempty S] (hS : 0 < Fintype.card S) :
    (PMF.uniformOfFintype S).collisionProbability = (Fintype.card S : ℝ)⁻¹ :=
  sorry

end PMF

end ProbabilityTheory
