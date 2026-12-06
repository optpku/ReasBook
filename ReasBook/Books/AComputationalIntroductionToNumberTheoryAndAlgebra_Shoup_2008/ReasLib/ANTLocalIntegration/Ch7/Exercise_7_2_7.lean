/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Algebra.ZMod

/-!
# Exercise 7.2.7 (source Exercise 7.9): the additive group of a finite field is elementary abelian

Shoup, §7.1.2, source Exercise 7.9 (carried under this item's injected label `Exercise 7.2.7`):

> Using the fundamental theorem of finite abelian groups, show that the additive group of a
> finite field of characteristic `p` and cardinality `p ^ w` is isomorphic to `ℤₚ^w`.

The proof route is the vector-space route: `F` is a finite-dimensional vector space over its
prime subfield `ZMod p`, whose scalar structure is `ZMod.algebra F p` (Lean's `Field` hierarchy
does not install a `Module (ZMod p) F` instance outright). Enlarging scalars from `ZMod p` to `F`
does not change the finite dimension `Module.finrank (ZMod p) F`, which is the source exponent
`w`, whereas `Module.finrank F F` is always `1` and is *not* the source dimension. A basis of `F`
over `ZMod p` makes the additive group of `F` additively equivalent to the coordinate space
`Fin w → ZMod p`.

`Field F` provides an `AddCommGroup F` instance in the current Mathlib, so the additive group of
`F` is written directly as `F ≃+ (Fin w → ZMod p)`. The main statement keeps the source's own
hypotheses (characteristic and cardinality) and quantifies over the source's exponent `w`.

The coordinate theorem is the reusable companion at the generic dimension
`Module.finrank (ZMod p) V = w`; the labelled entry is the source-facing cardinality form. The
declarations below carry no new data, so this item needs no sibling foundation module. All
theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- Exercise 7.2.7 (source Exercise 7.9): the additive group of a finite field `F` of
characteristic `p` and cardinality `p ^ w` is isomorphic to `ℤₚ^w`, rendered as the additive
group of `Fin w → ZMod p`. The additive group of `F` is written directly as `F`, since
`Field F` supplies its `AddCommGroup` structure. Primality of `p` is not a separate source
hypothesis: it follows from `[CharP F p]` and `hcard`, since `F` is nonempty. -/
theorem FiniteField.addEquivPiZMod (F : Type u) [Field F] [Fintype F] (p w : ℕ)
    [CharP F p] (hcard : Fintype.card F = p ^ w) :
    Nonempty (F ≃+ (Fin w → ZMod p)) := sorry

/-- Companion to Exercise 7.2.7: a finite-dimensional additive group `V` over `ZMod p` with
`Module.finrank (ZMod p) V = w` is additively equivalent to the coordinate space
`Fin w → ZMod p`. The witness comes from a basis of `V` over `ZMod p` (`Module.finBasis` and
`Module.Basis.equivFun`, projected through `LinearEquiv.toAddEquiv`). Primality of `p` is a
genuine side condition: `ZMod p` is a division ring only when `p` is prime, and the
coordinate space `Fin w → ZMod p` is a `ZMod p`-module exactly under that hypothesis. Moreover
`hfinrank` alone is not enough: `Module.finrank` is `0` for infinite-dimensional modules, so
finite dimensionality is a genuine separate assumption. -/
theorem zmodVectorSpace_addEquiv_coordinates (V : Type u) [AddCommGroup V] (p w : ℕ)
    [Fact p.Prime] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hfinrank : Module.finrank (ZMod p) V = w) :
    Nonempty (V ≃+ (Fin w → ZMod p)) := sorry

-- Canonical mathlib owners behind the source-facing entries.
#check @FiniteField.card
#check @Module.Basis.equivFun
#check @Module.finBasis
#check @LinearEquiv.toAddEquiv
#check @Module.card_eq_pow_finrank
#check @ZMod.card

end Ch7
