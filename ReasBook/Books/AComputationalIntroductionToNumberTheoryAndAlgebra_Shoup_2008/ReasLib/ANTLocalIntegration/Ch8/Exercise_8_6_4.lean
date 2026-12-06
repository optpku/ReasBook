/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_4_Collision
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Exercise 8.6.4 (book Exercise 8.37): the collision probability of an iid pair

The source states: let `X` and `X'` be independent random variables, both having the same
distribution on a set `S` of size `m`. Then the collision probability satisfies

  `P[X = X'] = ∑_{s ∈ S} P[X = s] ^ 2 ≥ 1 / m`.

In measure-theoretic terms the sample space is a probability space `(Ω, P)`, the common law of `X`
and `X'` is a probability mass function `p` on the finite type `S` (recorded through
`HasLaw X p.toMeasure P` and `HasLaw X' p.toMeasure P`), and independence is `IndepFun X X' P`. The
sum `∑ s, P[X = s] ^ 2` is the reusable PMF-level owner `PMF.selfCollision`, and
`m = Fintype.card S`.

The two independent clauses are separated: the exact value of the collision probability (1) and the
lower bound `1 / m` (2).
-/

open MeasureTheory ProbabilityTheory

public section

universe u v

namespace ProbabilityTheory.PMF

variable {Ω : Type u} [MeasurableSpace Ω] {S : Type v} [Fintype S] [MeasurableSpace S]
  [MeasurableSingletonClass S] {P : Measure Ω} [IsProbabilityMeasure P] {X X' : Ω → S}

/-- Exercise 8.6.4 (1). Let `X` and `X'` be independent random variables on a probability space
`(Ω, P)`, both with the same law `p.toMeasure` for a probability mass function `p` on the finite set
`S`. Then the collision probability is the exact sum of squared point masses
`P[X = X'] = ∑ s, P[X = s] ^ 2`, i.e. `P[X = X'] = ∑ s, (p s) ^ 2`. -/
theorem collisionProb_eq_sum_sq (p : PMF S) (hX : HasLaw X p.toMeasure P)
    (hX' : HasLaw X' p.toMeasure P) (h : IndepFun X X' P) :
    P.real {ω | X ω = X' ω} = ∑ s, (p s).toReal ^ 2 :=
  sorry

/-- Exercise 8.6.4 (2). Let `X` and `X'` be independent random variables on a probability space
`(Ω, P)`, both with the same law `p.toMeasure` for a probability mass function `p` on a finite set
`S` of size `m = Fintype.card S > 0`. Then the collision probability is at least `1 / m`:
`P[X = X'] ≥ 1 / m`. -/
theorem collisionProb_ge_inv_card (p : PMF S) (hX : HasLaw X p.toMeasure P)
    (hX' : HasLaw X' p.toMeasure P) (h : IndepFun X X' P) (hm : 0 < Fintype.card S) :
    (Fintype.card S : ℝ)⁻¹ ≤ P.real {ω | X ω = X' ω} :=
  sorry

end ProbabilityTheory.PMF
