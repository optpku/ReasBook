/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic

/-! # Remark 7 6 2: local Statement stage, source chapter7. -/

@[expose] public section

namespace ANT.Ch7

/-- The image of the canonical integer ring map is contained in every subring. -/
theorem integer_image_smallest_subring (R : Type*) [CommRing R] :
    ∀ S : Subring R, (Int.castRingHom R).range ≤ S := by sorry

theorem integer_image_is_bottom_subring (R : Type*) [CommRing R] :
    (Int.castRingHom R).range = ⊥ := by sorry

end ANT.Ch7

end
