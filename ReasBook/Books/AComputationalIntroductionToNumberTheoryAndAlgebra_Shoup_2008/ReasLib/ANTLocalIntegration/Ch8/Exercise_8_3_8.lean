/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_3_8_BitLinear
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_3_2_Independence
public import Mathlib.Probability.HasLaw

/-!
# Exercise 8.3.8 — three-wise independent linear combinations

Let `n ≥ 2`, `B := {0,1}`, and let `G` be a finite abelian group with `|G| > 1`. Suppose
that `{X_{ib}}` indexed by `Fin n × Bool` is a mutually independent family of random variables,
each uniformly distributed over `G`. For `β : Fin n → Bool` the source defines
`Y_β := X 0 (β 0) + ⋯ + X (n-1) (β (n-1))`, owned here as `LinearCombination X β`. The source
draws three conclusions, stated as three atomic labeled entries:

* `Exercise 8.3.8 (1)`: each `Y_β` is uniformly distributed over `G`;
* `Exercise 8.3.8 (2)`: the family `{Y_β}_{β : Fin n → Bool}` is `3`-wise independent;
* `Exercise 8.3.8 (3)`: the family `{Y_β}_{β : Fin n → Bool}` is not `4`-wise independent.

The counterexample for `(3)` uses, on the first two coordinates, the four bit tuples
`(false, false)`, `(true, true)`, `(false, true)`, `(true, false)`, with all other bits `false`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

universe v w

namespace ProbabilityTheory.Exercise_8_3_8

variable {Ω : Type w} {G : Type v} [MeasurableSpace Ω] [AddCommGroup G] [Finite G]
  [Nontrivial G] [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableAdd₂ G]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
  {X : Ω → Fin n → Bool → G}

/-- Exercise 8.3.8 (1): if `{X_{ib}}` indexed by `Fin n × Bool` is a mutually independent
family of random variables, each uniformly distributed over a finite abelian group `G` with
`|G| > 1`, then for every bit tuple `β : Fin n → Bool` the sum `Y_β = ∑ i, X i (β i)` is
uniformly distributed over `G`. -/
theorem hasLaw_linearCombination
    (hX : iIndepFun (fun p : Fin n × Bool ↦ fun ω ↦ X ω p.1 p.2) μ)
    (hXu : ∀ p : Fin n × Bool, HasLaw (fun ω ↦ X ω p.1 p.2) (uniformOn Set.univ) μ)
    (β : Fin n → Bool) :
    HasLaw (LinearCombination X β) (uniformOn Set.univ) μ := sorry

/-- Exercise 8.3.8 (2): under the same hypotheses, the family `{Y_β}_{β : Fin n → Bool}` of
sums is `3`-wise independent, i.e. every three-element subfamily is mutually independent. -/
theorem kWiseIndep_linearCombination_three
    (hX : iIndepFun (fun p : Fin n × Bool ↦ fun ω ↦ X ω p.1 p.2) μ)
    (hXu : ∀ p : Fin n × Bool, HasLaw (fun ω ↦ X ω p.1 p.2) (uniformOn Set.univ) μ) :
    kWiseIndep (fun β : Fin n → Bool ↦ LinearCombination X β) 3 μ := sorry

/-- Exercise 8.3.8 (3): under the same hypotheses, the family `{Y_β}_{β : Fin n → Bool}` of
sums is not `4`-wise independent. On the first two coordinates only, the four bit tuples
`(0,0)`, `(1,1)`, `(0,1)`, `(1,0)` (all later bits `false`) are distinct, and their sum relation
`Y_{0,0,…} + Y_{1,1,…} = Y_{0,1,…} + Y_{1,0,…}` rules out mutual independence of the four. -/
theorem not_kWiseIndep_linearCombination_four
    (hX : iIndepFun (fun p : Fin n × Bool ↦ fun ω ↦ X ω p.1 p.2) μ)
    (hXu : ∀ p : Fin n × Bool, HasLaw (fun ω ↦ X ω p.1 p.2) (uniformOn Set.univ) μ) :
    ¬ kWiseIndep (fun β : Fin n → Bool ↦ LinearCombination X β) 4 μ := sorry

end ProbabilityTheory.Exercise_8_3_8
