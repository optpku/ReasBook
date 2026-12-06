/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_9_1

/-!
# Remark 8.9.1: measures of randomness

This section discusses different ways to measure "how random" the distribution of a random
variable is, and the relations among these measures. The underlying measures of randomness are
those of Definition 8.9.1 and are owned by `ProbabilityTheory.PMF`: the collision probability
`PMF.selfCollision`, the guessing probability `PMF.guessingProbability`, and the distance from
uniform `PMF.distanceFromUniform`, each recorded against the book formulas in
`Ch8.Definition_8_9_1`. The relations among them are the subject of the later §8.9 items.

This remark introduces no new mathematical object, so its content is a direct reuse of the
existing owners via the checks below.
-/

open ProbabilityTheory PMF

universe u

/-! Remark 8.9.1: the canonical measures of randomness of a random variable on a finite set `S`.

The book's three measures of randomness are the canonical owners of Definition 8.9.1: the
collision probability `∑ s, P[X = s] ^ 2` as `PMF.selfCollision`, the guessing probability
`max P[X = s]` as `PMF.guessingProbability`, and the distance from uniform
`2⁻¹ * ∑ s, |P[X = s] - 1/m|` as `PMF.distanceFromUniform`, where `m = card S`. The relations among
these measures are the subject of the later §8.9 items and are not asserted here.

This remark introduces no new mathematical object, so the source-facing entry is the family of
direct checks below, each carrying its complete expected type. -/

/- Remark 8.9.1: collision probability `∑ s, p s ^ 2` as the `ENNReal`-valued owner
`PMF.selfCollision`, together with its real reading `∑ s, (p s).toReal ^ 2`. -/
#check (PMF.selfCollision : {S : Type u} → [Fintype S] → PMF S → ENNReal)
#check (PMF.selfCollision_toReal :
  ∀ {S : Type u} [Fintype S] (q : PMF S),
  (q.selfCollision).toReal = ∑ s, (q s).toReal ^ 2)

/- Remark 8.9.1: guessing probability `max P[X = s]` as `PMF.guessingProbability`, together
with its defining formula `(Finset.univ.sup q).toReal`. -/
#check (PMF.guessingProbability : {S : Type u} → [Fintype S] → PMF S → ℝ)
#check (PMF.guessingProbability_def :
  ∀ {S : Type u} [Fintype S] (q : PMF S),
  q.guessingProbability = (Finset.univ.sup q).toReal)

/- Remark 8.9.1: distance from uniform `2⁻¹ * ∑ s, |P[X = s] - 1/m|` as
`PMF.distanceFromUniform`, with its defining formula in terms of `m = card S`. -/
#check (PMF.distanceFromUniform : {S : Type u} → [Fintype S] → PMF S → ℝ)
#check (PMF.distanceFromUniform_def :
  ∀ {S : Type u} [Fintype S] (q : PMF S),
  q.distanceFromUniform = 2⁻¹ * ∑ s, |(q s).toReal - (Fintype.card S : ℝ)⁻¹|)
