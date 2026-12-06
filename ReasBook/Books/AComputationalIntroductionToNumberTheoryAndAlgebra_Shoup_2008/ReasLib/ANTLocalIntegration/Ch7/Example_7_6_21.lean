/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-! # Example 7 6 21: local Statement stage, source chapter7. -/

@[expose] public section

namespace ANT.Ch7

/-- For every prime, a quadratic irreducible quotient gives a field with p²
elements; this includes characteristic2 and odd primes alike. -/
theorem finite_field_prime_square (p : ℕ) [Fact p.Prime] :
    ∃ f : Polynomial (ZMod p), f.Monic ∧ f.natDegree = 2 ∧ Irreducible f ∧
      IsField (Polynomial (ZMod p) ⧸ Ideal.span {f}) ∧
      Nat.card (Polynomial (ZMod p) ⧸ Ideal.span {f}) = p ^ 2 := by sorry

end ANT.Ch7

end
