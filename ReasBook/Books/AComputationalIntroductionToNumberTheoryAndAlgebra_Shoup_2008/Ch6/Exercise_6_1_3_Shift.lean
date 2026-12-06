/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# The `g`-shifted abelian group on a fixed abelian group

Shoup, Exercise 6.1.3: for an abelian group `G` written additively and a fixed element
`g ∈ G`, the binary operation `a ⊙ b := a + b + g` again makes the underlying set `G` into an
abelian group.

The construction is exactly the transport of the ambient additive-abelian-group structure along the
translation `shiftEquiv g := Equiv.addRight g`, whose underlying map is `x ↦ x + g` with inverse
`y ↦ y + (-g)`; mathlib's `Equiv.addCommGroup` transfers the whole bundled structure along the
equivalence. The transported operation is
`a ⊙ b := (shiftEquiv g) ⁻¹ ((shiftEquiv g) a + (shiftEquiv g) b) = a + b + g`, so it is a
genuinely different `AddCommGroup G`, carried by the data owner `Ch6.shiftedAddCommGroup g`.

Because the shifted structure depends on the chosen element `g`, it cannot be a global inferable
instance: it is the explicit `def Ch6.shiftedAddCommGroup g`, and the companion lemmas of this
module refer to its shifted addition, zero, and negation through the *explicit* structure value
shown in the statement (for example `@Add.add G (shiftedAddCommGroup g).toAdd a b`), so that the
displayed fact is really about the transported structure and not about the ambient one.

This module is the reusable foundation for Chapter 6's conjugation/shift items; later items import
`Ch6.Exercise_6_1_3_Shift` directly instead of the full item file.
-/

@[expose] public section

universe u

namespace Ch6

/-- The translation equivalence `x ↦ x + g` of an additive abelian group, underlying the
`g`-shifted group operation. Its inverse is `y ↦ y + (-g)`, so it is the canonical mathlib
`Equiv.addRight g` owner for the shift used in Exercise 6.1.3. -/
def shiftEquiv {G : Type u} [AddCommGroup G] (g : G) : G ≃ G :=
  Equiv.addRight g

/-- Exercise 6.1.3: the `g`-shifted abelian-group structure on `G`, obtained by transporting the
ambient `AddCommGroup G` along the translation `Ch6.shiftEquiv g := Equiv.addRight g`. Its addition
is `a ⊙ b = a + b + g`, its zero is `-g`, and its inverse is `-a = -(a + g + g)`; these are
recorded by `shifted_add_apply`, `shifted_zero`, and `shifted_neg`. The construction is
parameterized by the explicit element `g`, so it is a named `def` rather than a globally inferable
instance. -/
@[reducible] def shiftedAddCommGroup {G : Type u} [AddCommGroup G] (g : G) : AddCommGroup G :=
  (shiftEquiv g).addCommGroup

/-- The displayed operation of Exercise 6.1.3: under the shifted structure
`Ch6.shiftedAddCommGroup g`, the sum of `a` and `b` is the ambient sum `a + b + g`, matching the
source's `a ⊙ b := a + b + g`. The structure value is referenced explicitly so the statement is
about the shifted addition rather than the ambient one. -/
theorem shifted_add_apply {G : Type u} [AddCommGroup G] (g a b : G) :
    @Add.add G (shiftedAddCommGroup g).toAdd a b = a + b + g :=
  sorry

/-- Commutativity of the shifted operation of Exercise 6.1.3: the transported addition
`a ⊙ b = a + b + g` is commutative, matching the source's conclusion that `G` under `⊙` is an
*abelian* group. -/
theorem shifted_add_comm {G : Type u} [AddCommGroup G] (g a b : G) :
    @Add.add G (shiftedAddCommGroup g).toAdd a b =
      @Add.add G (shiftedAddCommGroup g).toAdd b a :=
  sorry

/-- The identity element of the `g`-shifted group of Exercise 6.1.3 is `-g`, i.e. in the shifted
structure `Ch6.shiftedAddCommGroup g` the zero element is the ambient element `-g`. -/
theorem shifted_zero {G : Type u} [AddCommGroup G] (g : G) :
    @OfNat.ofNat G 0 (shiftedAddCommGroup g).toOfNat0 = -g :=
  sorry

/-- The inverse in the `g`-shifted group of Exercise 6.1.3: the shifted negative of `a` is the
ambient element `-(a + g + g)`, so the group inverse is `a ↦ -(a + g + g)`. -/
theorem shifted_neg {G : Type u} [AddCommGroup G] (g a : G) :
    @Neg.neg G (shiftedAddCommGroup g).toNeg a = -(a + g + g) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.1.3: the translation `Equiv.addRight`
-- (`x ↦ x + g`), its inverse `Equiv.addRight_symm`, and the structure transfer
-- `Equiv.addCommGroup`.
#check @Equiv.addRight
#check @Equiv.addRight_symm
#check @Equiv.addCommGroup
#check @Ch6.shiftEquiv
#check @Ch6.shiftedAddCommGroup
#check @Ch6.shifted_add_apply
#check @Ch6.shifted_add_comm
#check @Ch6.shifted_zero
#check @Ch6.shifted_neg
