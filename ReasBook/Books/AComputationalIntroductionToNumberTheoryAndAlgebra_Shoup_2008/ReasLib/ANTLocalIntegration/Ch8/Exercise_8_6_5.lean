/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_5_Independence
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Fintype.Card

/-!
# Exercise 8.6.5 (book Exercise 8.38): repeated query on a common predicate

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 267.



  `P[φ(X, Y) ∩ φ(X, Y')] ≥ α ^ 2`,

and if `Y` and `Y'` are both uniformly distributed over `T`, then

  `P[φ(X, Y) ∩ φ(X, Y') ∩ (Y ≠ Y')] ≥ α ^ 2 − α / |T|`.

In measure-theoretic terms the sample space is a probability space `(Ω, P)`; the two events
`{ω | φ (X ω) (Y ω)}` and `{ω | φ (X ω) (Y' ω)}` are the source's `φ(X, Y)` and `φ(X, Y')`; `α` is
inlined as `P.real {ω | φ (X ω) (Y ω)}`; the shared law of `Y` and `Y'` is recorded by
`HasLaw Y μ P` and `HasLaw Y' μ P` with an explicit law `μ : Measure T`; the source premise that
`X` has image `S` is `Function.Surjective X`; and the uniform case is
`μ = uniformOn (Set.univ : Set T)`. Mutual independence is `indepTriple X Y Y' P` from
`Ch8.Exercise_8_6_5_Independence`, which is the canonical `iIndepFun` owner rather than the weaker
pairwise independence.

The two independent source clauses are separated: the unconditional `α²` bound (1) and the
`α² − α / |T|` bound under `Y ≠ Y'` for uniform `Y, Y'` (2).
-/

open MeasureTheory ProbabilityTheory

public section

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω] {S T : Type u} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T] [Finite S] [Finite T] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → S} {Y Y' : Ω → T} {φ : S → T → Prop} {μ : Measure T}

/-- Exercise 8.6.5 (1). Suppose the family `X, Y, Y'` is mutually independent, `X` has image `S`
(i.e. `Function.Surjective X`), `Y` and `Y'` have the same law `μ` on `T`, and `φ` is a predicate on
`S × T`. With `α := P[φ(X, Y)]`, the probability that `φ` holds for both draws satisfies
`P[φ(X, Y) ∩ φ(X, Y')] ≥ α ^ 2`, i.e.
`P.real ({ω | φ (X ω) (Y ω)} ∩ {ω | φ (X ω) (Y' ω)}) ≥ (P.real {ω | φ (X ω) (Y ω)}) ^ 2`. -/
theorem exercise_8_6_5_one (hX : Function.Surjective X) (hXm : AEMeasurable X P) (hXY : indepTriple X Y Y' P)
    (hY : HasLaw Y μ P) (hY' : HasLaw Y' μ P) :
    (P.real {ω | φ (X ω) (Y ω)}) ^ 2
      ≤ P.real ({ω | φ (X ω) (Y ω)} ∩ {ω | φ (X ω) (Y' ω)}) :=
  sorry

/-- Exercise 8.6.5 (2). Under the hypotheses of clause (1), i.e. in particular `X` has image `S`
(`Function.Surjective X`), if in addition `T` is a finite set of positive size and `Y` and `Y'` are
both uniformly distributed over `T` (i.e. `μ` is the uniform law `uniformOn Set.univ`), then
conditioning on the draws being distinct costs at most `α / |T|`:
`P[φ(X, Y) ∩ φ(X, Y') ∩ (Y ≠ Y')] ≥ α ^ 2 − α / |T|`, i.e.
`P.real ({ω | φ (X ω) (Y ω)} ∩ {ω | φ (X ω) (Y' ω)} ∩ {ω | Y ω ≠ Y' ω})
  ≥ (P.real {ω | φ (X ω) (Y ω)}) ^ 2 − P.real {ω | φ (X ω) (Y ω)} / (Fintype.card T : ℝ)`. -/
theorem exercise_8_6_5_two [Fintype T] (hcard : 0 < Fintype.card T)
    (hX : Function.Surjective X) (hXm : AEMeasurable X P) (hXY : indepTriple X Y Y' P)
    (hY : HasLaw Y (uniformOn (Set.univ : Set T)) P)
    (hY' : HasLaw Y' (uniformOn (Set.univ : Set T)) P) :
    ((P.real {ω | φ (X ω) (Y ω)}) ^ 2 - P.real {ω | φ (X ω) (Y ω)} / (Fintype.card T : ℝ))
      ≤ P.real ({ω | φ (X ω) (Y ω)} ∩ {ω | φ (X ω) (Y' ω)} ∩ {ω | Y ω ≠ Y' ω}) :=
  sorry

end ProbabilityTheory
