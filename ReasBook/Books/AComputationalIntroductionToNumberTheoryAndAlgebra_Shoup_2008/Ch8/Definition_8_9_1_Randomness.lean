/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_4_Collision
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Data.Fintype.Card

/-!
# Measures of randomness of a probability mass function

The reusable owners behind Definition 8.9.1 of the book: for a probability mass function `p`
on a finite value set `S` of size `m`, the three *measures of randomness* are

* the collision probability `∑ s, (p s) ^ 2`, reusing the existing owner `PMF.selfCollision`;
* the guessing probability `max {p s : s ∈ S}`;
* the distance from uniform `2⁻¹ * ∑ s, |p s - 1 / m|`.

All three depend only on the law `p`, not on the underlying sample space, so the canonical owner
layer is a `PMF S` on a finite type `S`. The quantities are concrete data computed from `p`, hence
they live in `Type` (`ℝ≥0∞` for the collision/guessing masses, `ℝ` for the real readings used by the
leftover hash lemma inequalities); only the companion laws are proof obligations.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- `PMF.guessingProbability p` is the guessing probability `max {p s : s ∈ S}` of a probability
mass function `p` on a finite type `S`, read as a real number: the success probability of the
optimal single guess for a sample drawn from `p`. This is the concrete data owner of clause (2) of
Definition 8.9.1. -/
noncomputable def guessingProbability [Fintype S] (p : PMF S) : ℝ :=
  (Finset.univ.sup p).toReal

/-- Defining formula for `PMF.guessingProbability`: it is the largest point mass
`(Finset.univ.sup p).toReal` of `p`. -/
theorem guessingProbability_def [Fintype S] (p : PMF S) :
    p.guessingProbability = (Finset.univ.sup p).toReal :=
  sorry

/-- The guessing probability of the uniform probability mass function on a finite type `S` of size
`m > 0` equals `1 / m`; this is the source's uniform case `γ = 1 / m`. -/
theorem guessingProbability_uniform [Fintype S] [Nonempty S] (hS : 0 < Fintype.card S) :
    (PMF.uniformOfFintype S).guessingProbability = (Fintype.card S : ℝ)⁻¹ :=
  sorry

/-- `PMF.distanceFromUniform p` is the distance of a probability mass function `p` on a finite type
`S` of size `m` from the uniform law, `2⁻¹ * ∑ s, |p s - 1 / m|`: one half of the `L¹` distance of
`p` from the uniform distribution. This is the concrete data owner of clause (3) of
Definition 8.9.1. -/
noncomputable def distanceFromUniform [Fintype S] (p : PMF S) : ℝ :=
  2⁻¹ * ∑ s, |(p s).toReal - (Fintype.card S : ℝ)⁻¹|

/-- Defining formula for `PMF.distanceFromUniform`: it is one half of the finite sum of absolute
deviations `∑ s, |p s - 1 / m|` from the uniform mass `1 / m`. -/
theorem distanceFromUniform_def [Fintype S] (p : PMF S) :
    p.distanceFromUniform = 2⁻¹ * ∑ s, |(p s).toReal - (Fintype.card S : ℝ)⁻¹| :=
  sorry

/-- The distance from uniform of the uniform probability mass function on a finite type `S` of size
`m > 0` is `0`; this is the source's uniform case `δ = 0`. -/
theorem distanceFromUniform_uniform [Fintype S] [Nonempty S] (hS : 0 < Fintype.card S) :
    (PMF.uniformOfFintype S).distanceFromUniform = 0 :=
  sorry

/-- Real reading of the reused collision-probability owner: the collision probability of `p` is the
sum of squared point masses `∑ s, (p s) ^ 2`, here read in `ℝ` from `PMF.selfCollision`. This places
clause (1) of Definition 8.9.1 on the same real plane as `PMF.guessingProbability` and
`PMF.distanceFromUniform`. -/
theorem selfCollision_toReal [Fintype S] (p : PMF S) :
    (p.selfCollision).toReal = ∑ s, (p s).toReal ^ 2 :=
  sorry

end PMF

end ProbabilityTheory
