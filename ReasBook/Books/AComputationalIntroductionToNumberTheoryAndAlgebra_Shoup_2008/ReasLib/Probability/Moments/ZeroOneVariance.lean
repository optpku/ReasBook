/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Moments.Variance

/-!
# The variance bound for `0/1`-valued random variables

If a real-valued random variable `X` on a probability space `(Ω, μ)` takes only the values `0`
and `1` almost everywhere, then its variance satisfies `Var[X; μ] ≤ 1/4`. The bound is sharp:
it is attained by the fair Bernoulli law, for which `Var[X] = p q = 1/4` at `p = 1/2`.

The hypothesis is recorded as the almost-everywhere predicate `∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1`,
together with almost-everywhere measurability of `X`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace ProbabilityTheory

/-- A `0/1`-valued random variable has variance at most `1/4`: if `X ω = 0` or `X ω = 1`
almost everywhere and `X` is a.e. measurable, then `Var[X; μ] ≤ 1 / 4`. -/
theorem variance_zero_one_le_quarter {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) (hXm : AEMeasurable X μ) :
    Var[X; μ] ≤ 1 / 4 := sorry

end ProbabilityTheory

end
