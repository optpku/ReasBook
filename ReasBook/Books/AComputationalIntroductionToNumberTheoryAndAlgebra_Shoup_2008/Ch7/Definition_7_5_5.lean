/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Definition 7.5.5: the quotient ring (residue class ring)

Mathlib's `R ⧸ I` for an ideal `I` of a ring `R` is the quotient ring, or residue class ring, of
`R` modulo `I`; its elements are the residue classes. The residue class map is
`Ideal.Quotient.mk I : R →+* (R ⧸ I)`, and `Ideal.Quotient.eq` identifies equality of residue
classes with membership of the difference in `I`. This item names an existing canonical notion, so
the labeled entry below is a check-only bridge.
-/

public section

universe u

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

/- Definition 7.5.5. The ring `R ⧸ I` is the quotient ring, or residue class ring, of `R` modulo
the ideal `I`; its elements are the residue classes, the classes of elements of `R` under
`Ideal.Quotient.mk I`, with equality of residue classes characterized by `Ideal.Quotient.eq`. -/
#check (Ideal.Quotient.mk I : R →+* (R ⧸ I))
#check (Ideal.Quotient.ring I : Ring (R ⧸ I))
example (x y : R) :
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ x - y ∈ I :=
  Ideal.Quotient.eq

end
