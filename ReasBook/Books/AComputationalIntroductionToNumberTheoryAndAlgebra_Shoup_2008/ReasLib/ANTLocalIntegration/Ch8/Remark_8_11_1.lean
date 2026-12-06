/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_10_1
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section
open ProbabilityTheory

namespace Ch8

theorem uncountable_functions_nat_bool : Uncountable (ℕ → Bool) := by sorry

theorem not_countablyInfinite_functions_nat_bool :
    ¬ Definition_8_11_1.CountablyInfinite (ℕ → Bool) := by sorry

/-- The space of all infinite bit sequences is outside the book's countable sample
spaces. It can still carry a PMF with countable support, such as a point mass. -/
theorem infinite_coin_sequences_not_discrete_in_source_sense (p : PMF (ℕ → Bool)) :
    ¬ p.IsDiscrete := by sorry

end Ch8
