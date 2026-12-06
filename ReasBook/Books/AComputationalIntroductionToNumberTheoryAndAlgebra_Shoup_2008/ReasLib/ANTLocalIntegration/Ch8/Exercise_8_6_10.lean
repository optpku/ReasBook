/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_10_Collisions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_7_Assignment
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Assumption_8_6_1_Independence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_7_Distinct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_1_4_Bonferroni
public import Mathlib.Probability.Moments.Variance

/-!
# Exercise 8.6.10 (book Exercise 8.43): collisions in a 4-wise independent family

Let `{X i}_{i ∈ I}` be a finite, non-empty, 4-wise independent family of random variables, each
uniformly distributed over a set `S` of size `m`. For `i, j ∈ I` let `C (i, j)` be the indicator of
the event `X i = X j`, let `K = {(i, j) : i < j}` and let `Z = ∑_{(i, j) ∈ K} C (i, j)` count the
collision pairs. Writing `α` for the probability that the `X i` are distinct, the exercise asks:

* (a) the family `{C (i, j)}_{(i, j) ∈ K}` is pairwise independent;
* (b) `E[Z] = n(n − 1)/(2m)` and `Var[Z] = (1 − 1/m) E[Z]`, where `n = |I|`;
* (c) `α ≤ 1/E[Z]`, the second-moment bound from Exercise 8.1.1 applied to `Z > 0`;
* (d) `α ≤ 1/2` whenever `n(n − 1) ≥ 2m`.

The concrete data (collision event, indicators, index set `K`, count `Z`) live in
`Ch8.Exercise_8_6_10_Collisions`. The family is `4`-wise independent in the assignment-quantified
sense of `ProbabilityTheory.KWiseIndep` (Definition 8.3.7) and each coordinate is uniform over the
finite set `S`, as in `BallsAndBins.Setup`. Expectations are `∫ ω, F ω ∂P` and variances are
mathlib's real-valued `ProbabilityTheory.variance`; distinctness and non-vanishing are read through
the event `{ω | Function.Injective (fun i ↦ X i ω)}` and `{ω | 0 < Z ω}`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

universe u v

namespace Collisions

/-- Exercise 8.6.10 (a). If each `X i` is uniform over the finite set `S` of size `m` and the
family `X` is `4`-wise independent with respect to the probability measure `P`, then the collision
indicators `C p` of the increasing index pairs `p ∈ K` are pairwise independent: for distinct
`p, q ∈ indexPairs I`, the products of expectations factor,
`E[C p · C q] = E[C p] · E[C q]`. -/
theorem indicator_pairwise [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype S] [Nonempty S]
    [Fintype I] [Nonempty I] [DecidableEq I] [LinearOrder I] [DecidableEq S]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → S)
    (hmeas : ∀ i, Measurable (X i))
    (hunif : ∀ i, HasLaw (X i) (uniformOn (Set.univ : Set S)) P)
    (hindep : KWiseIndep X 4 P) :
    ∀ p ∈ indexPairs I, ∀ q ∈ indexPairs I, p ≠ q →
      ∫ ω, indicator X p.1 p.2 ω * indicator X q.1 q.2 ω ∂P =
        (∫ ω, indicator X p.1 p.2 ω ∂P) * (∫ ω, indicator X q.1 q.2 ω ∂P) := sorry

/-- Exercise 8.6.10 (b), first clause. If each `X i` is uniform over the finite set `S` of size `m`
and the family `X` is `4`-wise independent with respect to the probability measure `P`, then the
expected number of collision pairs is `E[Z] = n(n − 1)/(2m)`, where `n = |I|`. -/
theorem integral_count [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [Nonempty S]
    [Fintype I] [Nonempty I] [DecidableEq I] [LinearOrder I] [DecidableEq S]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → S)
    (hmeas : ∀ i, Measurable (X i))
    (hunif : ∀ i, HasLaw (X i) (uniformOn (Set.univ : Set S)) P)
    (hindep : KWiseIndep X 4 P) :
    ∫ ω, count X ω ∂P =
      (Fintype.card I * (Fintype.card I - 1) : ℝ) / (2 * Fintype.card S) := sorry

/-- Exercise 8.6.10 (b), second clause. If each `X i` is uniform over the finite set `S` of size
`m` and the family `X` is `4`-wise independent with respect to the probability measure `P`, then
`Var[Z] = (1 − 1/m) E[Z]`, i.e. `variance (count X) P = (1 − 1/m) ∫ ω, count X ω ∂P`, where
`m = |S|` and `n = |I|`. -/
theorem variance_count [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [Nonempty S]
    [Fintype I] [Nonempty I] [DecidableEq I] [LinearOrder I] [DecidableEq S]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → S)
    (hmeas : ∀ i, Measurable (X i))
    (hunif : ∀ i, HasLaw (X i) (uniformOn (Set.univ : Set S)) P)
    (hindep : KWiseIndep X 4 P) :
    variance (count X) P =
      (1 - (Fintype.card S : ℝ)⁻¹) * ∫ ω, count X ω ∂P := sorry

/-- Exercise 8.6.10 (c). Under the same hypotheses, the distinctness probability `α` is at most
the reciprocal of the expected collision count:
`P[Fun i ↦ X i is injective] ≤ (E[Z])⁻¹`, via the second-moment bound of Exercise 8.1.1 applied
to the collision count `Z`, which is positive off the distinctness event. -/
theorem distinct_le_inv_integral_count [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Nonempty S] [Fintype I] [Nonempty I] [DecidableEq I] [LinearOrder I] [DecidableEq S]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → S)
    (hmeas : ∀ i, Measurable (X i))
    (hunif : ∀ i, HasLaw (X i) (uniformOn (Set.univ : Set S)) P)
    (hindep : KWiseIndep X 4 P) (hn : 2 ≤ Fintype.card I) :
    P.real {ω | Function.Injective (fun i ↦ X i ω)} ≤ (∫ ω, count X ω ∂P)⁻¹ := sorry

/-- Exercise 8.6.10 (d). Under the same hypotheses, if `n(n − 1) ≥ 2m`, i.e.
`|I| * (|I| − 1) ≥ 2 * |S|`, then the distinctness probability satisfies `α ≤ 1/2`. -/
theorem distinct_le_half [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [Nonempty S]
    [Fintype I] [Nonempty I] [LinearOrder I]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → S)
    (hmeas : ∀ i, Measurable (X i))
    (hunif : ∀ i, HasLaw (X i) (uniformOn (Set.univ : Set S)) P)
    (hindep : KWiseIndep X 4 P)
    (hcard : 2 * Fintype.card S ≤ Fintype.card I * (Fintype.card I - 1)) :
    P.real {ω | Function.Injective (fun i ↦ X i ω)} ≤ 1 / 2 := sorry

/-- The collision indicators, indexed by actual distinct unordered pairs, are pairwise independent. -/
theorem indicator_pairwise_independent [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype S] [Nonempty S]
    [Fintype I] [Nonempty I] [DecidableEq I] [LinearOrder I] [DecidableEq S]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → S)
    (hmeas : ∀ i, Measurable (X i)) (hunif : ∀ i, HasLaw (X i) (uniformOn Set.univ) P)
    (hindep : KWiseIndep X 4 P) :
    Pairwise fun a b : {p : I × I // p ∈ indexPairs I} ↦
      IndepFun (indicator X a.val.1 a.val.2) (indicator X b.val.1 b.val.2) P := by sorry

end Collisions
