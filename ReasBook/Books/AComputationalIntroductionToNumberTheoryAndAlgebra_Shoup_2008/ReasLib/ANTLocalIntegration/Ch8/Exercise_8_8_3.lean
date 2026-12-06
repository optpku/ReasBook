/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Statistical distance of `0/1`-valued random variables (Exercise 8.8.3)

For `0/1`-valued random variables `X` and `Y` the book's statistical distance
`Δ[X; Y] = 2⁻¹ * ∑_{s ∈ {0,1}} |P[X = s] - P[Y = s]|` collapses to the absolute difference of the
single probabilities `|P[X = 1] - P[Y = 1]|`, because the masses at `0` are determined by the masses
at `1`. The law-level statement is recorded first against the existing owner
`PMF.statisticalDistance` on `PMF Bool`, with `true` playing the role of the source value `1`; the
random-variable reading `P[X = 1]` as `(P.map X).toMeasure {true}` follows as a companion bridge.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

/-- Exercise 8.8.3: for `0/1`-valued random variables `X` and `Y` with laws `p q : PMF Bool`, the
statistical distance satisfies `Δ[X; Y] = |P[X = 1] - P[Y = 1]|`, with `true` denoting the source
value `1`. -/
theorem statisticalDistance_eq_abs_bernoulli_true_sub (p q : PMF Bool) :
    p.statisticalDistance q = |(p true).toReal - (q true).toReal| :=
  sorry

/-- Exercise 8.8.3, random-variable form: for `0/1`-valued random variables `X, Y : Ω → Bool` on the
sample space `Ω` with law `P : PMF Ω`, `Δ[X; Y] = |P[X = 1] - P[Y = 1]|`, where
`P[X = 1] = (P.map X).toMeasure {true}`. -/
theorem statisticalDistance_map_eq_abs_toMeasure_map_singleton {Ω : Type u}
    (P : PMF Ω) (X Y : Ω → Bool) :
    (P.map X).statisticalDistance (P.map Y) =
      |((P.map X).toMeasure {true}).toReal - ((P.map Y).toMeasure {true}).toReal| :=
  sorry

end PMF

end ProbabilityTheory

end
