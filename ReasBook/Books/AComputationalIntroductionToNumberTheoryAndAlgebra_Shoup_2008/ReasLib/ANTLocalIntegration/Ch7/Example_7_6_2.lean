/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic

/-! # Example 7 6 2: local Statement stage, source chapter7. -/

@[expose] public section

namespace ANT.Ch7

theorem quotient_natural_ring_map {R : Type*} [CommRing R] (I : Ideal R) :
    Function.Surjective (Ideal.Quotient.mk I) ∧ RingHom.ker (Ideal.Quotient.mk I) = I := by sorry

theorem quotient_natural_map_mul_one {R : Type*} [CommRing R] (I : Ideal R) (a b : R) :
    Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I b ∧
      Ideal.Quotient.mk I 1 = 1 := by sorry

end ANT.Ch7

end
