/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Theorem 16.17.7: irreducible factorizations in a principal ideal domain

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 473.


Translation. A PID is `[CommRing D] [IsDomain D] [IsPrincipalIdealRing D]`; its canonical
`UniqueFactorizationMonoid` instance is `PrincipalIdealRing.to_uniqueFactorizationMonoid`. A
factorization of `a : D` is a nonempty multiset `f : Multiset D` of irreducible elements whose
product `f.prod` is `a` up to a unit, recorded as `Associated f.prod a`. The source's assertion is
the existence part only; uniqueness is treated elsewhere.
-/

public section

namespace PrincipalIdealRing

variable {D : Type u} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]

/- info: Canonical reuse: the PID-to-UFD instance, which is what turns the source statement into
an instance of the UFD existence theorem. -/
#check @PrincipalIdealRing.to_uniqueFactorizationMonoid

/- info: Canonical reuse: in a `WfDvdMonoid`, a non-unit element has a nonempty irreducible
factorization with product exactly equal to it. -/
#check @WfDvdMonoid.not_unit_iff_exists_factors_eq

/- info: Canonical reuse: the canonical noncomputable multiset of irreducible factors in a PID. -/
#check @PrincipalIdealRing.factors

/- info: Canonical reuse: every member of `PrincipalIdealRing.factors a` is irreducible and its
product is associated to `a`, for `a ≠ 0`. -/
#check @PrincipalIdealRing.factors_spec

/-- Theorem 16.17.7: in a principal ideal domain, every non-zero non-unit element is associated to
the product of a nonempty multiset of irreducible elements. -/
theorem exists_irreducible_factorization (a : D) (ha0 : a ≠ 0) (hau : ¬ IsUnit a) :
    ∃ f : Multiset D, (∀ b ∈ f, Irreducible b) ∧ Associated f.prod a ∧ f ≠ ∅ :=
  by
    obtain ⟨f, h, hp, hne⟩ := (WfDvdMonoid.not_unit_iff_exists_factors_eq a ha0).mp hau
    exact ⟨f, h, hp ▸ Associated.refl a, hne⟩

end PrincipalIdealRing
