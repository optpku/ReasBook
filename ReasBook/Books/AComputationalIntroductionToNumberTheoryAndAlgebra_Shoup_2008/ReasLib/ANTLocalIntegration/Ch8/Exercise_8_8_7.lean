/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import Mathlib.Probability.Distributions.Uniform

/-!
# Keys of an injective hash family and uniform-key statistical distance

Book Exercise 8.64 (= Exercise 8.8.7): let `{Φ_r}_{r ∈ R}` be a family of hash functions from `S` to
`T` such that every `Φ_r` is injective, and suppose that for `H` uniform on the finite set `R` the
laws of `Φ_H(s)` and `Φ_H(s')` satisfy `Δ[Φ_H(s); Φ_H(s')] ≤ ε` for all `s, s' ∈ S`, with
`ε ∈ [0,1]`. Then `|R| ≥ (1 - ε) |S|`.

Here a hash family is a plain function `Φ : R → S → T` (the repository convention), `H` uniform on
`R` is `PMF.uniformOfFintype R`, the law of `Φ_H(s)` is the push-forward
`(PMF.uniformOfFintype R).map (Φ · s)`, and `Δ` is `PMF.statisticalDistance` from
Definition 8.8.1. The companion theorem
`HashFamily.collisionFiber_card_le_of_map_uniform_statisticalDistance_le` records the equivalent
collision-count form used by the ε-almost-universal vocabulary.
-/

public section

universe u v w

noncomputable section

namespace HashFamily

variable {R : Type u} {S : Type v} {T : Type w}

/-- Exercise 8.8.7 (book Exercise 8.64): if each keyed hash function `Φ r` is injective on `S` and
the uniform-key images `Φ_H(s)` and `Φ_H(s')` are `ε`-close in statistical distance for every pair
`s s' ∈ S`, with `0 ≤ ε ≤ 1`, then `(1 - ε) * |S| ≤ |R|`. The index set `R` is the source's family
index, hence nonempty. -/
theorem card_le_card_of_injective_map_uniform_statisticalDistance_le
    [Fintype R] [Fintype S] [Fintype T] [Nonempty R] (Φ : R → S → T) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hinj : ∀ r, Function.Injective (Φ r))
    (hdist : ∀ s s' : S, @ProbabilityTheory.PMF.statisticalDistance T _
        ((PMF.uniformOfFintype R).map (Φ · s)) ((PMF.uniformOfFintype R).map (Φ · s')) ≤ ε) :
    (Fintype.card R : ℝ) ≥ (1 - ε) * (Fintype.card S : ℝ) :=
  sorry

end HashFamily

end

end
