/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Definition 7.5.4: multiplication on `R / I`

Shoup, §7.3 Ideals and quotient rings:

> Using this theorem we can now unambiguously define multiplication on `R / I` as follows:
> for `a, b ∈ R`, `[a]_I · [b]_I := [ab]_I`.

Mathlib already equips the quotient `R ⧸ I` with multiplication as part of the canonical
`CommRing (R ⧸ I)` structure, and the residue class map `Ideal.Quotient.mk I : R →+* (R ⧸ I)`
is a ring homomorphism. The labeled entry below therefore identifies the existing operation
(`#check`) and records the representative formula `[a]_I · [b]_I = [ab]_I` as the `map_mul`
bridge, rather than defining a parallel multiplication on the quotient.
-/

public section

universe u

namespace Ch7

variable {R : Type u} [CommRing R]

/-
Definition 7.5.4: multiplication on `R ⧸ I` is the multiplication of the canonical quotient
ring structure, and the residue class map is a ring homomorphism, so
`[a]_I · [b]_I` is computed from representatives.
-/
variable (I : Ideal R)

#check (Ideal.Quotient.mk I : R →+* (R ⧸ I))
#check (inferInstance : CommRing (R ⧸ I))
#check (map_mul (Ideal.Quotient.mk I) : ∀ a b : R,
  Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I b)

/-- Definition 7.5.4: multiplication of residue classes in `R ⧸ I` is well defined on
representatives, `[a]_I · [b]_I = [a * b]_I`, i.e.
`Ideal.Quotient.mk I a * Ideal.Quotient.mk I b = Ideal.Quotient.mk I (a * b)`. -/
theorem mul_mk_mul (I : Ideal R) (a b : R) :
    Ideal.Quotient.mk I a * Ideal.Quotient.mk I b = Ideal.Quotient.mk I (a * b) :=
  sorry

/-- Definition 7.5.4: the same representative law in the direction `[a * b]_I = [a]_I · [b]_I`,
matching the displayed formula with the product of representatives on the right. -/
theorem mk_mul (I : Ideal R) (a b : R) :
    Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I b :=
  sorry

end Ch7

end
