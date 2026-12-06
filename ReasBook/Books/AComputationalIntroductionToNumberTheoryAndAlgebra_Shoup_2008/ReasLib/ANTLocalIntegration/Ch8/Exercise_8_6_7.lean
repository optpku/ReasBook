/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_6_7_Distinct
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Exercise 8.6.7 (book Exercise 8.40): the uniform family maximizes the probability of distinctness

The source states: let `{X i}_{i ∈ I}` be a finite, non-empty, mutually independent family of random
variables, each `X i` uniformly distributed over a finite set `S`; let `{Y i}_{i ∈ I}` be another
finite, non-empty, mutually independent family, where each `Y i` has the *same* distribution `q` and
takes values in `S`. Writing `α` for the probability that the `X i` are distinct and `β` for the
probability that the `Y i` are distinct, the exercise asks to show `β ≤ α`, using the previous
exercise (Exercise 8.6.6 on the elementary symmetric sums).

Both `α` and `β` are read as sample-space probabilities of the distinctness event
`{ω | Function.Injective (fun i ↦ X i ω)}`; the reusable law-level owner `PMF.distinctProb` and its
reduction to `Finset.esymmSum` (Exercise 8.6.6) live in `Ch8.Exercise_8_6_7_Distinct`. The labelled
source-facing entry `distinct_prob_le_uniform` below is the actual inequality `β ≤ α`.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory

@[expose] public section

universe u v

namespace PMF

variable {I : Type u} {S : Type v}

/-- `Exercise 8.6.7` (book Exercise 8.40). Let `X : I → Ωx → S` be a finite, non-empty, mutually
independent family on a probability space `(Ωx, Px)`, each coordinate `X i` uniform over the finite
set `S`; and let `Y : I → Ωy → S` be another finite, non-empty, mutually independent family on a
probability space `(Ωy, Py)`, each coordinate `Y i` sharing the common law `q` and taking values in
`S`, rendered as `q.support ⊆ (Finset.univ : Finset S)`. If `α` is the
probability that the `X i` are distinct and `β` the probability that the `Y i` are distinct, then
`β ≤ α`. Using the previous exercise, the distinctness probability is maximized by the uniform law,
so the (arbitrarily distributed) `Y` family cannot beat the uniform `X` family. The family `Y` takes
values in `S` with common law `q : PMF S`; both probabilities are evaluated with the law-level owner
`PMF.distinctProb` through the bridge `PMF.distinctProb_iidLaw`, and bounded by
`PMF.distinctProb_le_uniform`. -/
theorem distinct_prob_le_uniform
    {I : Type u} [Fintype I] [Nonempty I]
    {S : Type v} [Fintype S] [Nonempty S]
    {Ωx : Type u} [MeasurableSpace Ωx] {Ωy : Type u} [MeasurableSpace Ωy]
    {Px : Measure Ωx} [IsProbabilityMeasure Px] {Py : Measure Ωy} [IsProbabilityMeasure Py]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [DecidableEq I] [DecidableEq S]
    (X : I → Ωx → S) (hXlaw : ∀ i, HasLaw (X i) (PMF.uniformOfFintype S).toMeasure Px)
    (hXind : iIndepFun X Px)
    (Y : I → Ωy → S) (q : PMF S) (hYlaw : ∀ i, HasLaw (Y i) q.toMeasure Py)
    (hYsupp : q.support ⊆ (Finset.univ : Finset S))
    (hYind : iIndepFun Y Py) :
    Py.real {ω | Function.Injective (fun i ↦ Y i ω)} ≤
      Px.real {ω | Function.Injective (fun i ↦ X i ω)} :=
  sorry

end PMF
