/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_9_1_Entropy
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_4
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Uniform

/-!
# Exercise 8.9.1: collision, guessing, distance from uniform, min and Rényi entropy

The source introduces a random variable `X` on a finite set `S` of size `m` with collision
probability `β`, guessing probability `γ` and distance `δ` from uniform (Definition 8.9.1), and then

1. shows `β = P[X = X']` for an independent copy `X'`;
2. identifies `δ` with the statistical distance `Δ[X; Y]` from a uniform `Y` on `S`;
3. records the uniform case `β = γ = 1 / m` and `δ = 0`;
4. names `log₂ (1 / γ)` the *min entropy* of `X`;
5. names `log₂ (1 / β)` the *Rényi entropy* of `X`.

All quantities depend only on the law `p : PMF S` of `X`, so the owners are the existing
`PMF.selfCollision` (with the real reading `PMF.collisionProbability`), `PMF.guessingProbability`,
`PMF.distanceFromUniform` and `PMF.statisticalDistance`; clauses (1)–(3) are thin source-facing
bridges to them, and clauses
(4)–(5) are the new concrete real-valued data owners `PMF.minEntropy` and `PMF.renyiEntropy`,
built on the base-2 logarithm `Real.log x / Real.log 2`.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u v

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exercise 8.9.1 (1). Let `X` and `X'` be independent random variables on a probability space
`(Ω, P)`, both with the same law `p.toMeasure` for a probability mass function `p` on the finite set
`S`. Then the collision probability `β` of `X` is the probability that the two copies collide,
`β = P[X = X']`. This is the Exercise 8.37 identity read against `PMF.collisionProbability`, the
real reading of `PMF.selfCollision`. -/
theorem collisionProbability_eq_prob_eq_of_independent_copies [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : PMF S) {X X' : Ω → S} (hX : HasLaw X p.toMeasure P)
    (hX' : HasLaw X' p.toMeasure P) (h : IndepFun X X' P) :
    p.collisionProbability = P.real {ω | X ω = X' ω} :=
  sorry

-- Theorem 8.9.1 owns the exact comparison with the uniform law.
#check @distanceFromUniform_eq_statisticalDistance_uniform

/-- Exercise 8.9.1 (3), first clause. If `X` is uniformly distributed over the finite set `S` of
size `m > 0`, then its collision probability is `β = 1 / m`. -/
theorem collisionProbability_uniform_eq [Fintype S] [Nonempty S] (hS : 0 < Fintype.card S) :
    (PMF.uniformOfFintype S).collisionProbability = (Fintype.card S : ℝ)⁻¹ :=
  sorry

/-- Exercise 8.9.1 (3), second clause. If `X` is uniformly distributed over the finite set `S` of
size `m > 0`, then its guessing probability is `γ = 1 / m`. -/
theorem guessingProbability_uniform_eq [Fintype S] [Nonempty S] (hS : 0 < Fintype.card S) :
    (PMF.uniformOfFintype S).guessingProbability = (Fintype.card S : ℝ)⁻¹ :=
  sorry

/-- Exercise 8.9.1 (3), third clause. If `X` is uniformly distributed over the finite set `S` of
size `m > 0`, then its distance from uniform is `δ = 0`. -/
theorem distanceFromUniform_uniform_eq_zero [Fintype S] [Nonempty S] (hS : 0 < Fintype.card S) :
    (PMF.uniformOfFintype S).distanceFromUniform = 0 :=
  sorry

end PMF

end ProbabilityTheory
