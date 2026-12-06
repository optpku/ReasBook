/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# Example 7.1.2: the residue classes `ℤₙ` form a ring

Shoup Example 7.2, carried under this item's label `Example 7.1.2`: for `n ≥ 1`, the set `ℤₙ` of
residue classes, with the multiplication and addition defined in §2.5 by operating on
representatives, forms a ring.

The source's `ℤₙ` is mathlib's `ZMod n`, `[a]ₙ` is the cast `(a : ZMod n)`, and the
representative rules `[a]ₙ + [b]ₙ = [a + b]ₙ`, `[a]ₙ * [b]ₙ = [a * b]ₙ` are the ring-hom
properties of `Int.castRingHom (ZMod n)`. The canonical ring structure is the shipped
instance `ZMod.commRing n`, which is commutative with unity; it is available for every `n : ℕ`
and hence in particular for `n ≥ 1`. The §2.5 quotient presentation is identified with `ZMod n`
by the ring isomorphism `Int.quotientSpanNatEquivZMod n`, which is checked under the label
`Example 7.5.5` in `Ch7/Example_7_5_5.lean`.
-/

/- Example 7.1.2: for every `n : ℕ`, `ZMod n` — the source's `ℤₙ` — is a commutative ring with
unity under the representative-induced addition and multiplication; in particular this holds
for every `n ≥ 1`. -/
#check (ZMod.commRing : ∀ n : ℕ, CommRing (ZMod n))
