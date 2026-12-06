/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn

/-! # Remark 4 5 2: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- Effective square-root-of-minus-one ingredient: a nonsquare supplies the
root by one explicit modular power. No deterministic polynomial-time nonsquare
search is asserted in this source paragraph. -/
theorem root_minus_one_from_nonsquare (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (gamma : (ZMod p)ˣ) (hg : ¬ IsSquare gamma) :
    (gamma ^ ((p - 1) / 4)) ^ 2 = -1 := by sorry

theorem root_minus_one_exists (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ beta : (ZMod p)ˣ, beta ^ 2 = -1 := by sorry

end ANT.Ch4

end
