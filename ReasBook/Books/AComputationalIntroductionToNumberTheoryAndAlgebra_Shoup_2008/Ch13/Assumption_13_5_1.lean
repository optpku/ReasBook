/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Defs

/-!
# The ambient field `F` (Assumption 13.5.1)

Shoup, Section 13.5 "Vector spaces and dimension" opens with the standing convention
`Assumption 13.5.1`: *throughout this section, `F` denotes a field*. This is a section-scoped
ambient hypothesis rather than a new mathematical object: the canonical Lean owner of "`F` is a
field" is mathlib's class `Field F`. Every following item in the section fixes a type `F` together
with a `[Field F]` instance and then works with an `F`-module `V`.

Consequently this item introduces no new declaration. The source's prose "a module over a field is
also called a vector space" is captured by the combination `[Field F] [AddCommGroup V]
[Module F V]` (an `F`-module over a field, whose additive structure is an abelian group), and the
later vocabulary — subspace, quotient space, `F`-vector space
homomorphism/isomorphism/automorphism — is realized by mathlib's `Submodule`,
`Submodule.Quotient`, `LinearMap`, `LinearEquiv`, and `Module.End` over such an `F` (whose
carrier is `V` with `[AddCommGroup V] [Module F V]`). Downstream items should bind `[Field F]`
directly rather than importing this file.
-/

universe u

/- Assumption 13.5.1: throughout this section, `F` denotes a field. The canonical owner of the
coefficient-field hypothesis is mathlib's class `Field`, so an `F`-vector space is the hypothesis
bundle `[Field F] [AddCommGroup V] [Module F V]`. -/
#check (Field : Type u → Type u)
