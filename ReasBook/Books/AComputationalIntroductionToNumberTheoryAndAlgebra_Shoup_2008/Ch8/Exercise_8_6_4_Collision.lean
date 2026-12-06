/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Fintype.Card

/-!
# Collision probability of a probability mass function

The reusable core owner of Exercise 8.6.4 (the book's Exercise 8.37): the *self-collision*
`PMF.selfCollision p = ∑ s, p s ^ 2` of a probability mass function `p` on a finite type `S`, i.e.
the sum of squared point masses (the Rényi-2 / Simpson index of `p`). Equivalent readings, which the
companion API makes explicit, are the collision probability `P[X = X']` of two independent copies of
`p`, and the mass that the product law `p.toMeasure ⊗ p.toMeasure` assigns to the diagonal of
`S × S`.

The quantity is concrete data computed directly from `p` (a `ℝ≥0∞`-valued function), so the owner
lives in `Type`, not `Prop`; only its companion laws are proof obligations. The lower bound
`1 / m ≤ selfCollision p` for a finite set of size `m > 0` is the discrete Cauchy–Schwarz /
power-mean fact `(∑ s, p s) ^ 2 ≤ (Fintype.card S) * ∑ s, p s ^ 2` combined with the normalization
`∑ s, p s = 1`.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- `PMF.selfCollision p` is the sum of the squared point masses `∑ s, p s ^ 2` of a probability
mass function `p` on a finite type `S`. It is the collision probability of two independent random
variables drawn from `p` (Exercise 8.6.4), also known as the Rényi-2 index / Simpson index of `p`.
This is the concrete data owner of the quantity computed by the source. -/
noncomputable def selfCollision [Fintype S] (p : PMF S) : ℝ≥0∞ :=
  ∑ s, p s ^ 2

/-- Defining formula for `PMF.selfCollision`: it is the finite sum of squared point masses
`∑ s, p s ^ 2`. -/
theorem selfCollision_eq_sum [Fintype S] (p : PMF S) :
    p.selfCollision = ∑ s, p s ^ 2 :=
  sorry

/-- The mass assigned by the product law `p.toMeasure ⊗ p.toMeasure` to the diagonal
`Set.diagonal S = {(s, s) : s ∈ S}` is exactly the self-collision `p.selfCollision`. Equivalently,
the diagonal event `X = X'` for two independent copies has probability `∑ s, p s ^ 2`. This is the
named bridge between the sample-space reading `P[X = X']` and the PMF-level data owner. -/
theorem prod_toMeasure_diagonal [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF S) : (p.toMeasure.prod p.toMeasure) (Set.diagonal S) = p.selfCollision :=
  sorry

/-- The lower bound of Exercise 8.6.4: for a probability mass function `p` on a finite type `S` of
size `m > 0`, the self-collision satisfies `1 / m ≤ ∑ s, p s ^ 2`. This is the PMF-level form of
the source's `P[X = X'] ≥ 1 / m`. -/
theorem selfCollision_ge_inv_card [Fintype S] (hS : 0 < Fintype.card S) (p : PMF S) :
    (Fintype.card S : ℝ≥0∞)⁻¹ ≤ p.selfCollision :=
  sorry

/-- The self-collision of the uniform probability mass function on a finite type `S` of size
`m > 0` equals `1 / m`; this is the equality case exhibiting sharpness of the `1 / m` bound. -/
theorem selfCollision_uniform [Fintype S] (hS : 0 < Fintype.card S) :
    selfCollision (PMF.ofFintype (fun _ : S ↦ (Fintype.card S : ℝ≥0∞)⁻¹) (by sorry)) =
      (Fintype.card S : ℝ≥0∞)⁻¹ :=
  sorry

end PMF

end ProbabilityTheory
