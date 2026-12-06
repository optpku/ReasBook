/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Remark 6 5 1: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem classification_of_cyclic_groups (G : Type*) [AddCommGroup G] [IsAddCyclic G] :
    Nonempty (G ≃+ ℤ) ∨ ∃ n : ℕ, 0 < n ∧ Nonempty (G ≃+ ZMod n) := by sorry

end ANT.Ch6

end
