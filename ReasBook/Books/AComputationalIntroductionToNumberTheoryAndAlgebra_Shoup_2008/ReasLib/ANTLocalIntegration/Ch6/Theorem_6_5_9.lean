/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Theorem 6 5 9: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem cyclic_subgroup_and_quotient (G : Type*) [AddCommGroup G] [IsAddCyclic G]
    (H : AddSubgroup G) : IsAddCyclic H ∧ IsAddCyclic (G ⧸ H) := by exact ⟨inferInstance, isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)⟩

end ANT.Ch6

end
