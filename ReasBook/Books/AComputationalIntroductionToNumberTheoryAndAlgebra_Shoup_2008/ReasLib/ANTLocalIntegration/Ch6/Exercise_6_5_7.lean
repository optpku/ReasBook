/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Exercise 6 5 7: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

/-- Theorem 2.40 recovered by counting elements of each possible order in a
cyclic group of order n, as requested by textbook Exercise 6.44. -/
theorem sum_totient_divisors (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, d.totient = n := by sorry

end ANT.Ch6

end
