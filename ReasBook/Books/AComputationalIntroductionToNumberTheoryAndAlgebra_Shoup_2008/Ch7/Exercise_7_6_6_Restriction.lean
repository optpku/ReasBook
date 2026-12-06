/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Restriction of a ring homomorphism to a subring and its kernel (Exercise 7.6.6)

For a semiring `R`, a semiring `R'`, a ring homomorphism `ρ : R →+* R'`, and a subring
`S : Subring R`, the restriction of `ρ` to `S` is the bundled ring homomorphism
`ρ.domRestrict S : S →+* R'`, whose underlying function is `ρ` composed with the inclusion
`Subring.subtype S`. Clause (1) of the source, "the restriction `τ` is a ring homomorphism", is
exactly the type of this bundled owner, and its value rule is the shipped `RingHom.restrict_apply`.

The reusable content is clause (2), the kernel identity `Ker τ = Ker ρ ∩ S`, expressed through the
canonical mathlib owners as the preimage `Ideal.comap (Subring.subtype S) (RingHom.ker ρ)`: the
elements of `S` whose image under `ρ` is `0`. Later restriction/kernel items in Chapter 7 should
import this module directly.
-/

public section

universe u v

namespace RingHom

variable {R : Type u} {R' : Type v} [Ring R] [Semiring R']

/-- Restriction kernel identity of Exercise 7.6.6, intersection form: for a ring homomorphism
`ρ : R →+* R'` and a subring `S ≤ R`, the kernel of the restriction `ρ.domRestrict S` is the
preimage `Ideal.comap (Subring.subtype S) (ker ρ)`, i.e. the source's `Ker ρ ∩ S` read inside `S`
via the inclusion `Subring.subtype S`. -/
theorem restrictKernel (ρ : R →+* R') (S : Subring R) :
    ker (ρ.domRestrict S) = Ideal.comap (Subring.subtype S) (ker ρ) :=
  sorry

/-- Membership characterization of `restrictKernel`: an element `x : S` lies in the kernel of the
restriction `ρ.domRestrict S` exactly when `ρ x = 0`. This is the source's elementwise reading of
membership in `Ker ρ ∩ S`. -/
theorem mem_restrictKernel_iff (ρ : R →+* R') (S : Subring R) (x : S) :
    x ∈ ker (ρ.domRestrict S) ↔ ρ x = 0 :=
  sorry

/-- Value rule for the restriction: the restriction `ρ.domRestrict S` agrees with `ρ` on `S`. This
is the canonical owner `RingHom.restrict_apply`, restated as the source's defining property of the
restriction `τ : S →+* R'`. -/
theorem restrictKernel_apply (ρ : R →+* R') (S : Subring R) (x : S) :
    ρ.domRestrict S x = ρ x :=
  sorry

end RingHom

end
