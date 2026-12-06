/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Definition 6 5 3: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

/-- Cyclic means that one element generates the whole group. -/
theorem cyclic_iff_single_generator (G : Type*) [AddCommGroup G] :
    IsAddCyclic G ↔ ∃ a : G, AddSubgroup.zmultiples a = ⊤ := by sorry

/-- Finitely generated means that some finite tuple generates the whole group. -/
def IsFinitelyGenerated (G : Type*) [AddCommGroup G] : Prop :=
  ∃ k : ℕ, ∃ a : Fin k → G, AddSubgroup.closure (Set.range a) = ⊤

end ANT.Ch6

end
