/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.IntegralDomain

/-! # Theorem 7 7 2: local Statement stage, source chapter7. -/

@[expose] public section

namespace ANT.Ch7

/-- Every finite subgroup of the units of an integral domain is cyclic. -/
theorem finite_domain_units_subgroup_cyclic (D : Type*) [CommRing D] [IsDomain D]
    (G : Subgroup Dˣ) [Finite G] : IsCyclic G := isCyclic_subgroup_units G

end ANT.Ch7

end
