/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Ring.Subring.Defs

/-!
# Exercise 7.5.4: the intersection of an ideal and a subring is an ideal of the subring

Shoup, §7.3 "Ideals and quotient rings" (source prose prints this as EXERCISE 7.28):
"Let `I` be an ideal of `R`, and `S` a subring of `R`. Show that `I ∩ S` is an ideal of `S`."

A set intersection `I ∩ S` computed inside `R` is not literally an `Ideal S`; the canonical typed
owner is the preimage of `I` under the inclusion `Subring.subtype S : S →+* R`, namely the mathlib
ideal `Ideal.comap (Subring.subtype S) I : Ideal S`. Its closure laws are fields of `Ideal.comap`,
supplied by mathlib, so no separate "is an ideal" predicate is introduced. The elementwise reading
of membership in `I ∩ S` inside `S` is recorded by `exercise_7_5_4_mem_iff`.
-/

public section

universe u

namespace Ch7

/-- Exercise 7.5.4 (source EXERCISE 7.28). Let `I` be an ideal of a commutative ring `R` and let
`S` be a subring of `R`. Then `I ∩ S` is an ideal of `S`. The canonical typed owner is
`Ideal.comap (Subring.subtype S) I : Ideal S`, the preimage of `I` under the inclusion
`Subring.subtype S : S →+* R`, whose closure laws are the fields supplied by mathlib's
`Ideal.comap`. This entry identifies that owner across the two canonical presentations of the
inclusion, through `Subring.toSubsemiring`. -/
theorem exercise_7_5_4_ideal_comap {R : Type u} [CommRing R] (I : Ideal R) (S : Subring R) :
    Ideal.comap (Subring.subtype S) I = Ideal.comap S.toSubsemiring.subtype I :=
  sorry

/-- Exercise 7.5.4 (underlying set). The underlying set of the ideal `I ∩ S` of `S` is the
preimage `(Subring.subtype S) ⁻¹' I` of `I` under the inclusion `S →+* R`, i.e. the set of
`s : S` whose image `(s : R)` lies in `I`. -/
theorem exercise_7_5_4_coe_comap {R : Type u} [CommRing R] (I : Ideal R) (S : Subring R) :
    (Ideal.comap (Subring.subtype S) I : Set S) = (Subring.subtype S) ⁻¹' (I : Set R) :=
  sorry

/-- Exercise 7.5.4 (membership). Membership form of the ideal of `S` corresponding to `I ∩ S`: for any
ideal `I` of `R`, subring `S` of `R`, and `s : S`, the element `s` lies in
`Ideal.comap (Subring.subtype S) I` exactly when its image `(s : R)` lies in `I`. -/
theorem exercise_7_5_4_mem_iff {R : Type u} [CommRing R] (I : Ideal R) (S : Subring R) (s : S) :
    s ∈ Ideal.comap (Subring.subtype S) I ↔ (s : R) ∈ I :=
  sorry

end Ch7

end
