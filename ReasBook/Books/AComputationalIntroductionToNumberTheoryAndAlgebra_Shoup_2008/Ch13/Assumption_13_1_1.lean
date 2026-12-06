/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Defs

universe u

/-!
# Assumption 13.1.1: the coefficient ring convention of Section 13.1

Shoup, Section 13.1: "Throughout this section, `R` denotes a ring (i.e., a commutative ring
with unity)." This is the canonical mathlib typeclass `CommRing R`, which supplies the
additive commutative group structure, the multiplicative commutative monoid structure with a
one, and the distributivity laws.
-/

/- Assumption 13.1.1: throughout Section 13.1, `R` denotes a ring in the sense of a
commutative ring with unity; downstream statements take the coefficient type `R : Type u`
with the instance binder `[CommRing R]`, and module binders such as `[AddCommGroup M]` and
`[Module R M]`. -/
#check (CommRing : Type u → Type u)
