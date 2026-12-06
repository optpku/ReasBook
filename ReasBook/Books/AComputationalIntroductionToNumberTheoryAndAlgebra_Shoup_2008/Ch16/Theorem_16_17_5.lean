/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Theorem 16.17.5: principal ideal domains are unique factorization domains

Source (Shoup, printed Theorem 16.37). If `D` is a PID, then `D` is a UFD. Here a PID is
`[CommRing D] [IsDomain D] [IsPrincipalIdealRing D]`, and a UFD is the canonical
`UniqueFactorizationMonoid D` class; the reusable inference path is the Mathlib instance
`PrincipalIdealRing.to_uniqueFactorizationMonoid`.
-/

public section

namespace PrincipalIdealRing

/-- If `D` is a principal ideal domain, then `D` is a unique factorization monoid.

Every nonzero nonunit of `D` factors into irreducibles uniquely up to order and
multiplication by units, as expressed by `UniqueFactorizationMonoid D`. -/
theorem isPrincipalIdealRing_toUniqueFactorizationMonoid (D : Type u) [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] : UniqueFactorizationMonoid D :=
  PrincipalIdealRing.to_uniqueFactorizationMonoid

end PrincipalIdealRing

/- Theorem 16.17.5: a principal ideal ring that is an integral domain is a unique factorization monoid. -/
section
variable (D : Type u) [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
#check (PrincipalIdealRing.to_uniqueFactorizationMonoid (R := D) : UniqueFactorizationMonoid D)
end
