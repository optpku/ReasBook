/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ConditionalProbability

/-!
# Chain rule for conditional probabilities

In a probability space, the probability of the intersection of the first `n`
events is the product of the successive conditional probabilities. Each event
is conditioned on its preceding prefix, with the empty prefix of probability 1.
The last full intersection may have probability zero.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace ProbabilityTheory

/-- Chain rule written with consecutive prefix intersections. -/
theorem prob_iInter_eq_prod_cond (A : ℕ → Set Ω) (n : ℕ)
    (hMeas : ∀ i < n, MeasurableSet (A i)) (hA : ∀ i < n, μ (⋂ j < i, A j) ≠ 0) :
    μ (⋂ j < n, A j) = ∏ i < n, μ[⋂ j < i + 1, A j | ⋂ j < i, A j] := by sorry

/-- Successor form, separating the final conditional probability. -/
theorem prob_iInter_succ_eq_prod_cond (A : ℕ → Set Ω) (n : ℕ)
    (hMeas : ∀ i ≤ n, MeasurableSet (A i)) (hA : ∀ i ≤ n, μ (⋂ j < i, A j) ≠ 0) :
    μ (⋂ j < n + 1, A j) =
      μ[⋂ j < n + 1, A j | ⋂ j < n, A j] * ∏ i < n, μ[⋂ j < i + 1, A j | ⋂ j < i, A j] := by sorry

end ProbabilityTheory

end
