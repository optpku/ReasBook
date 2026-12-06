/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.ChainRule

/-!
# Exercise 8.5: the chain rule

The textbook's events A₁,…,Aₙ are indexed from zero. Only the intersection
before the final event is required to have nonzero probability.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

public section

/-- The `i`th factor is the conditional probability of event `A i` given all earlier events.
The empty earlier prefix has probability one, so the first factor is `μ (A 0)`. -/
theorem source_conditional_chain_rule {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : ℕ → Set Ω) (n : ℕ) (hn : 0 < n)
    (hMeas : ∀ i < n, MeasurableSet (A i))
    (hPrefix : μ (⋂ j < n - 1, A j) ≠ 0) :
    μ (⋂ j < n, A j) = ∏ i < n, μ[A i | ⋂ j < i, A j] := by sorry

end
