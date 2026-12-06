/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Proposition 6 5 3: source-faithful local Statement stage. -/

@[expose] public section

namespace ANT.Ch6

/-- The transition paragraph announces the two subgroup-structure theorems.
Their common classification consequence is that every subgroup is mG; in the
finite case m may be chosen to be a positive divisor of the group order. -/
theorem cyclic_subgroups_are_integer_images (G : Type*) [AddCommGroup G] [IsAddCyclic G]
    (H : AddSubgroup G) : ∃ m : ℕ, H = integerImage (G := G) (m : ℤ) := by sorry

theorem finite_cyclic_subgroups_divisor_images (G : Type*) [AddCommGroup G] [IsAddCyclic G]
    [Finite G] (H : AddSubgroup G) :
    ∃ d : ℕ, 0 < d ∧ d ∣ Nat.card G ∧ H = integerImage (G := G) (d : ℤ) := by sorry

end ANT.Ch6

end
