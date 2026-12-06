/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic

/-! # Remark 7 7 2: local Statement stage, source chapter7. -/

@[expose] public section

namespace ANT.Ch7

/-- The exponent-one case follows from the theorem for finite subgroups of
units in an integral domain, since a prime residue ring is a field. -/
theorem prime_residue_units_cyclic (p : ℕ) [Fact p.Prime] : IsCyclic (ZMod p)ˣ := by sorry

end ANT.Ch7

end
