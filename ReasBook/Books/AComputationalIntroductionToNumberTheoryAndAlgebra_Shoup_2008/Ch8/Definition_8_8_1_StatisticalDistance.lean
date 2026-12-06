/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ENNReal.Real

/-!
# Statistical distance of probability mass functions

The reusable core owner behind Definition 8.8.1 of the book. For random variables `X` and `Y` taking
values in a finite set `S`, the book defines the *statistical distance*
`Δ[X; Y] := 2⁻¹ * ∑_{s ∈ S} |P[X = s] − P[Y = s]|`. The source observes that this quantity depends
only on the distributions of `X` and `Y`, so the canonical owner layer is a pair of probability mass
functions `p q : PMF S` on a finite value set `S`:

* `PMF.statisticalDistance p q = 2⁻¹ * ∑ s, |(p s).toReal - (q s).toReal|`.

The distance is concrete data computed from the pair `(p, q)` (an `ℝ`-valued function), so the owner
lives in `Type`, not `Prop`; only the companion laws (nonnegativity, bounds, symmetry, triangle
inequality) are proof obligations. `(p s).toReal` reads the source's `P[X = s]` as a real number,
matching the chapter's other real-valued `PMF` data owners such as `PMF.distanceFromUniform`.

The two laws `p q` are explicit parameters, not a bundled structure: several competing choices of
laws coexist, so no canonical instance is registered for the distance. The only ambient typeclass is
`Fintype S`, required because the book's sum is a finite sum over `S`. This primitive owner is
imported directly by `Ch8/Definition_8_8_1.lean` and later §8.8/§8.9 consumers.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- `PMF.statisticalDistance p q` is the statistical distance `Δ[p; q]` of two probability mass
functions `p q` on a finite type `S`, defined as one half of the `L¹` distance of the point masses,
`2⁻¹ * ∑ s, |(p s).toReal - (q s).toReal|`. This is the concrete data owner of Definition 8.8.1. -/
noncomputable def statisticalDistance [Fintype S] (p q : PMF S) : ℝ :=
  2⁻¹ * ∑ s, |(p s).toReal - (q s).toReal|

/-- Defining formula for `PMF.statisticalDistance`: it is one half of the finite sum of absolute
deviations `2⁻¹ * ∑ s, |p s - q s|`. -/
theorem statisticalDistance_def [Fintype S] (p q : PMF S) :
    p.statisticalDistance q = 2⁻¹ * ∑ s, |(p s).toReal - (q s).toReal| :=
  sorry

end PMF

end ProbabilityTheory
