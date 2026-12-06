/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Notation 7.5.3: congruence, cosets, and addition in the quotient `R / I`

Shoup, §7.3 Ideals and quotient rings:

> Let `I` be an ideal of a ring `R`. Since `I` is an additive subgroup of `R`, we write
> `a ≡ b (mod I)` to mean `a - b ∈ I`, and form the additive quotient group `R/I` of cosets.
> The coset of `I` containing `a` is `[a]_I = a + I = {a + x : x ∈ I}`, and addition is defined
> by `[a]_I + [b]_I := [a + b]_I`.

The coset `[a]_I` is mathlib's class `Ideal.Quotient.mk I a` in the canonical quotient
`R ⧸ I`; the congruence is equality of these classes, characterized by
`Ideal.Quotient.mk_eq_mk_iff_sub_mem`. The description `a + I` is recovered by membership in
the fibre of the quotient map over `a`, and additive quotient-group equality is described by
`QuotientAddGroup.eq`.
-/

public section

universe u

namespace Ch7

open Ideal QuotientAddGroup

variable {R : Type u} [CommRing R]

/-- Notation 7.5.3: `a ≡ b (mod I)`, i.e. `a - b ∈ I`, is exactly equality of the cosets
`[a]_I = [b]_I` in `R ⧸ I`. -/
theorem notation_7_5_3_congruent_iff_sub_mem (I : Ideal R) (a b : R) :
    Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔ a - b ∈ I :=
  sorry

/-- Notation 7.5.3: `b` lies in the coset `[a]_I = a + I` exactly when `b ≡ a (mod I)`. -/
theorem notation_7_5_3_mem_coset_iff_sub_mem (I : Ideal R) (a b : R) :
    (Ideal.Quotient.mk I b : R ⧸ I) = Ideal.Quotient.mk I a ↔ b - a ∈ I :=
  sorry

/-- Notation 7.5.3: the coset `[a]_I = a + I = {a + x : x ∈ I}` consists exactly of the
representatives `b` whose class is `[a]_I`, namely the translates `a + x` with `x ∈ I`. -/
theorem notation_7_5_3_mem_coset_iff_exists_add_mem (I : Ideal R) (a b : R) :
    (Ideal.Quotient.mk I b : R ⧸ I) = Ideal.Quotient.mk I a ↔ ∃ x ∈ I, a + x = b :=
  sorry

/-- Notation 7.5.3: addition in `R ⧸ I` is defined on coset representatives,
`[a]_I + [b]_I = [a + b]_I`. -/
theorem notation_7_5_3_mk_add (I : Ideal R) (a b : R) :
    Ideal.Quotient.mk I (a + b) = Ideal.Quotient.mk I a + Ideal.Quotient.mk I b :=
  sorry

/-- Notation 7.5.3: the zero coset `[0]_I = I` is the zero of the additive quotient. -/
theorem notation_7_5_3_mk_zero (I : Ideal R) :
    Ideal.Quotient.mk I (0 : R) = 0 :=
  sorry

#check (Ideal.Quotient.mk_eq_mk_iff_sub_mem :
  ∀ {R : Type u} [CommRing R] {I : Ideal R} (x y : R),
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ x - y ∈ I)
#check (QuotientAddGroup.eq :
  ∀ {G : Type u} [AddGroup G] {s : AddSubgroup G} {a b : G},
    (a : G ⧸ s) = b ↔ -a + b ∈ s)

end Ch7
