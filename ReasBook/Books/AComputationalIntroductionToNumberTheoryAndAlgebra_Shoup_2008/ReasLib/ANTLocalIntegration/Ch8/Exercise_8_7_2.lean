/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_2_CollisionBound
public import Mathlib.Probability.Independence.Basic

/-!
# Exercise 8.7.2 (book Exercise 8.48)

Let `{Φ r}_{r ∈ R}` be an `ε`-almost universal family of hash functions from `S` to `T`, so that
for every distinct `s ≠ s'` the collision count bound `#(collisionFiber Φ s s') ≤ ε * |R|` holds,
equivalently the keywise collision probability `P[Φ_H(s) = Φ_H(s')]` is at most `ε` for a uniform
key `H` on `R`.
Let `H`, `X`, `X'` be random variables on a probability space `Ω`, where `H` is uniformly
distributed over the key set `R` (the Lean hypothesis is `P.map H = uniformOn Set.univ`), and
both `X` and `X'` take values in `S`, and assume that `H` and `(X, X')` are independent. Then

`P[Φ_H(X) = Φ_H(X')] ≤ P[X = X'] + ε`.

The reusable joint-law form is `HashFamily.collisionProbability_le_add` in
`Ch8.Exercise_8_7_2_CollisionBound`.
-/

open MeasureTheory ProbabilityTheory

public section

universe uR uS uT uΩ

namespace HashFamily

variable {R : Type uR} {S : Type uS} {T : Type uT} {Ω : Type uΩ}
  [Fintype R] [Nonempty R] [Fintype S] [DecidableEq T] [MeasurableSpace R] [MeasurableSpace S]
  [MeasurableSpace Ω] [MeasurableSingletonClass R] [MeasurableSingletonClass S]

/-- Exercise 8.7.2, book Exercise 8.48. The book definition of an `ε`-almost universal
family (the notion `IsAlmostUniversal` introduced for Definition 8.7.1) makes
`Φ : R → S → T` ε-almost universal when the collision count satisfies
`#(collisionFiber Φ s s') ≤ ε * |R|` for every distinct pair `s ≠ s'`, equivalently
`P[Φ_H(s) = Φ_H(s')] ≤ ε` for a key `H` uniform over `R`; this is recorded as
`HashFamily.IsAlmostUniversal Φ ε`, a condition on the family `Φ` and not on the current
key random variable `H`; it is the assertion that the collision count is at most `ε * |R|`
for all distinct inputs. For a key `H` uniformly distributed over `R` and random inputs
`X`, `X' : Ω → S` such that `H` is independent of `(X, X')`, the source's probability
comparison is
`P[Φ (H ω) (X ω) = Φ (H ω) (X' ω)] ≤ P[X ω = X' ω] + ε`. -/
theorem collisionProbability_le_of_almostUniversal (Φ : R → S → T) (H : Ω → R)
    (X X' : Ω → S) (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℚ)
    (hH : Measurable H) (hXX' : Measurable fun ω ↦ (X ω, X' ω))
    (hUniform : P.map H = uniformOn (Set.univ : Set R))
    (hIndep : IndepFun H (fun ω ↦ (X ω, X' ω)) P)
    (hε : 0 ≤ ε) (hAU : HashFamily.IsAlmostUniversal Φ ε) :
    P.real {ω | Φ (H ω) (X ω) = Φ (H ω) (X' ω)} ≤
      P.real {ω | X ω = X' ω} + (ε : ℝ) :=
  sorry

end HashFamily

end
