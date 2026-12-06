/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_8_2_PredicateMax
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_8_4_Mixture
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Data.Fintype.Pi

/-!
# Statistical distance as a max over predicates (Remark 8.8.2)

Immediately after Theorem 8.31 the book restates it as the max formula
`Δ[X; Y] = max { |P[φ(X)] − P[φ(Y)]| : φ a predicate on S }` for random variables `X` and `Y`
with values in a finite set `S`. Since `Δ` depends only on the laws of `X` and `Y`, the source
equality is stated on the pushed-forward laws `p.map X` and `p.map Y`, with the right-hand side the
finite maximum `PMF.statisticalDistanceOf` of the test imbalance over `S → Bool`.

The source-facing owner of `Δ[X; Y]` is `PMF.statisticalDistanceOfRandomVariables` from
`Ch8.Definition_8_8_2`; the labeled theorem below bridges it to the law-level maximum owner
`PMF.statisticalDistanceOf`.

The reusable law-level owners `PMF.testImbalance` and `PMF.statisticalDistanceOf` live in
`Ch8.Remark_8_8_2_PredicateMax`, together with the pointwise bound, attainedness, and the bound
`PMF.statisticalDistanceOf p q ≤ p.statisticalDistance q` supplied by Theorem 8.31.

The max formula `Δ[X; Y] = max { |P[φ(X)] - P[φ(Y)]| : φ : S → Bool }` depends on the extremal
predicate `φ₀ s := (P[X = s] < P[Y = s])` attaining the maximum: the sum of the positive parts of
`P[X = s] - P[Y = s]` is exactly `Δ[X; Y]`. Hence the primary statement here is the read-off
inequality `|P[φ(X)] - P[φ(Y)]| ≤ Δ[X; Y]` for every predicate `φ`, together with attainedness of
the source maximum by `φ₀`. The reverse orientation (`Δ[X; Y] ≤` a predicate maximum) is recorded
separately, because `Finset.univ.sup'` over `S → Bool` also ranges over the constant-`false` test
with imbalance `0`.
-/

open ProbabilityTheory

public section

universe u

namespace ProbabilityTheory

namespace PMF

universe uΩ

/-- Remark 8.8.2: for random variables `X` and `Y` with values in a finite set `S` and common law
`p`, the statistical distance `Δ[X; Y] = 2⁻¹ * ∑ s, |P[X = s] - P[Y = s]|` equals the maximum
`max { |P[φ(X)] - P[φ(Y)]| : φ a predicate on S }` over all predicates `φ : S → Bool`. The
right-hand side is the canonical law-level maximum `PMF.statisticalDistanceOf` on the
pushed-forward laws `p.map X` and `p.map Y`, which by `PMF.statisticalDistanceOf_def` is the finite
maximum `Finset.univ.sup'` of the test imbalance `PMF.testImbalance`. -/
theorem statisticalDistanceOfRandomVariables_eq_sup_testImbalance {Ω : Type u} {S : Type u}
    [Fintype S] [DecidableEq S] (p : PMF Ω) (X Y : Ω → S) :
    p.statisticalDistanceOfRandomVariables X Y =
      (p.map X).statisticalDistanceOf (p.map Y) :=
  sorry

/-- Remark 8.8.2: every predicate `φ : S → Bool` has test imbalance at most the statistical distance
`Δ[X; Y] = 2⁻¹ * ∑ s, |P[X = s] - P[Y = s]|` of the random variables `X` and `Y`, i.e.
`|P[φ(X)] - P[φ(Y)]| ≤ Δ[X; Y]`; this is the direction in which `Δ[X; Y]` bounds every term of the
source's maximum `max { |P[φ(X)] - P[φ(Y)]| : φ is a predicate on S }`. -/
theorem testImbalance_le_statisticalDistanceOfRandomVariables {Ω : Type u}
    {S : Type u} [Fintype S] (p : PMF Ω) (X Y : Ω → S) (φ : S → Bool) :
    (p.map X).testImbalance φ (p.map Y) ≤ p.statisticalDistanceOfRandomVariables X Y :=
  sorry

/-- Remark 8.8.2: the maximum `max { |P[φ(X)] - P[φ(Y)]| : φ is a predicate on S }` is attained by
the predicate `φ₀ s := (P[X = s] < P[Y = s])`; for random variables `X` and `Y` with values in a
finite nonempty set `S`, some predicate `φ` realizes `Δ[X; Y] = |P[φ(X)] - P[φ(Y)]|`. -/
theorem exists_testImbalance_eq_statisticalDistanceOfRandomVariables
    {Ω : Type u} {S : Type u} [Fintype S] [Nonempty S] (p : PMF Ω)
    (X Y : Ω → S) :
    ∃ φ : S → Bool, (p.map X).testImbalance φ (p.map Y) =
      p.statisticalDistanceOfRandomVariables X Y :=
  sorry

end PMF

end ProbabilityTheory
