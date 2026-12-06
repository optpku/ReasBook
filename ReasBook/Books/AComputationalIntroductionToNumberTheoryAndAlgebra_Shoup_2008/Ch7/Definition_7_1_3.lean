/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Basic

/-!
# Definition 7.1.3: the `a`-multiplication map

Let `R` be a ring; throughout Chapter 7 this means `[CommRing R]` (Definition 7.1.1). For a fixed
`a ∈ R`, distributivity shows that the map `b ↦ a * b` from `R` to `R` is a homomorphism of the
underlying additive group. This is the `a`-multiplication map.

The canonical owner is `AddMonoidHom.mulLeft a : R →+ R`, whose additivity is built from
`mul_zero` and `mul_add`. It needs only `[NonUnitalNonAssocSemiring R]`, so it is the natural
bundled additive homomorphism and no new owner is introduced here.
-/

public section

universe u

namespace Ch7

/-
Definition 7.1.3: for a ring `R` and `a : R`, the `a`-multiplication map is the bundled
additive-group homomorphism `AddMonoidHom.mulLeft a : R →+ R`, whose underlying function sends
`b` to `a * b`.
-/
#check (AddMonoidHom.mulLeft : ∀ {R : Type u} [CommRing R], R → R →+ R)

/-
Definition 7.1.3: the underlying function of the `a`-multiplication map sends `b` to `a * b`.
-/
#check (AddMonoidHom.coe_mulLeft : ∀ {R : Type u} [CommRing R], ∀ a : R,
  ⇑(AddMonoidHom.mulLeft a) = fun b => a * b)

end Ch7

end
