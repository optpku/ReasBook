/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Probability.Distributions.Uniform

/-!
# Statistical distance (Definition 8.8.1)

For random variables `X` and `Y` taking values in a finite set `S`, the book defines the
*statistical distance* `Δ[X; Y] := 2⁻¹ * ∑_{s ∈ S} |P[X = s] − P[Y = s]|`, and records in
Theorem 8.30 the range `0 ≤ Δ[X; Y] ≤ 1`, together with `Δ[X; X] = 0`, symmetry
`Δ[X; Y] = Δ[Y; X]`, and the triangle inequality `Δ[X; Z] ≤ Δ[X; Y] + Δ[Y; Z]`.

Since the source notes that `Δ` depends only on the distributions of the random variables, the
reusable owner is `PMF.statisticalDistance` on laws `p q : PMF S`, defined in
`Ch8.Definition_8_8_1_StatisticalDistance` (imported here). The declarations below are the thin
source-facing bridges recording the book formula and the random-variable reading `Δ[X; Y]`, and the
atomic companions for the four clauses of Theorem 8.30.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- Definition 8.8.1 (1): for a random variable `X` with law `p` on a finite set `S` and a random
variable `Y` with law `q`, the statistical distance is `2⁻¹ * ∑ s, |P[X = s] - P[Y = s]|`, read here
against the concrete data owner `PMF.statisticalDistance`. -/
theorem statisticalDistance_eq_half_sum_abs [Fintype S] (p q : PMF S) :
    p.statisticalDistance q = 2⁻¹ * ∑ s, |(p s).toReal - (q s).toReal| :=
  sorry

/-- Definition 8.8.1 (2), random-variable form: for random variables `X, Y : Ω → S` on a finite
sample space with law `p : PMF Ω`, the statistical distance `Δ[X; Y]` is one half of the finite sum of
absolute deviations of the point masses of the pushed-forward laws `p.map X` and `p.map Y`,
`2⁻¹ * ∑ s, |P[X = s] - P[Y = s]|`. This is the source's `Δ[X; Y]` reading together with its
observation that the distance "depends only on the distributions of `X` and
`Y`". -/
theorem statisticalDistance_map {Ω : Type u} [Fintype S]
    (p : PMF Ω) (X Y : Ω → S) :
    (p.map X).statisticalDistance (p.map Y) =
      2⁻¹ * ∑ s, |((p.map X) s).toReal - ((p.map Y) s).toReal| :=
  sorry

/-- Definition 8.8.1 (3), Theorem 8.30 (i) lower bound: the statistical distance is nonnegative,
`0 ≤ Δ[X; Y]`. -/
theorem statisticalDistance_nonneg [Fintype S] (p q : PMF S) :
    0 ≤ p.statisticalDistance q :=
  sorry

/-- Definition 8.8.1 (4), Theorem 8.30 (i) upper bound: the statistical distance is at most `1`,
`Δ[X; Y] ≤ 1`. -/
theorem statisticalDistance_le_one [Fintype S] (p q : PMF S) :
    p.statisticalDistance q ≤ 1 :=
  sorry

/-- Definition 8.8.1 (5), Theorem 8.30 (ii): the statistical distance of a law from itself
vanishes, `Δ[X; X] = 0`. -/
theorem statisticalDistance_self [Fintype S] (p : PMF S) :
    p.statisticalDistance p = 0 :=
  sorry

/-- Definition 8.8.1 (6), Theorem 8.30 (iii): the statistical distance is symmetric,
`Δ[X; Y] = Δ[Y; X]`. -/
theorem statisticalDistance_comm [Fintype S] (p q : PMF S) :
    p.statisticalDistance q = q.statisticalDistance p :=
  sorry

/-- Definition 8.8.1 (7), Theorem 8.30 (iv): the statistical distance satisfies the triangle
inequality, `Δ[X; Z] ≤ Δ[X; Y] + Δ[Y; Z]`. -/
theorem statisticalDistance_triangle [Fintype S] (p q r : PMF S) :
    p.statisticalDistance r ≤ p.statisticalDistance q + q.statisticalDistance r :=
  sorry

/-- Canonical test case: the statistical distance of a law `p` on a nonempty finite set `S`
from the uniform law `PMF.uniformOfFintype S` is `2⁻¹ * ∑ s, |1 / m - P[X = s]|`, the
uniform-versus-`p` reading used by Definition 8.9.1's distance from uniform
(`PMF.distanceFromUniform`). -/
theorem statisticalDistance_uniform [Fintype S] [Nonempty S] (p : PMF S) :
    (PMF.uniformOfFintype S).statisticalDistance p =
      2⁻¹ * ∑ s, |(Fintype.card S : ℝ)⁻¹ - (p s).toReal| :=
  sorry

end PMF

end ProbabilityTheory
