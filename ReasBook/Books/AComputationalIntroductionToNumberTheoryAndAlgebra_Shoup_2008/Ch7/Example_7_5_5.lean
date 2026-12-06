/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.QuotientRing

/-! # Example 7.5.5: `ZMod n` is the quotient ring `ℤ ⧸ nℤ`

Shoup, Example 7.38, carried under this item's label `Example 7.5.5`:

> For each `n ≥ 1`, the ring `ℤ_n` is precisely the quotient ring `ℤ/nℤ`.

This item identifies existing canonical notions: `ℤ_n` is mathlib's `ZMod n`, the ideal `nℤ` is
`Ideal.span {(n : ℤ)}`, and the quotient ring `ℤ/nℤ` is `ℤ ⧸ Ideal.span {(n : ℤ)}`. The
canonical ring isomorphism is `Int.quotientSpanNatEquivZMod n`. -/

/- Example 7.5.5: for every `n : ℕ`, `ZMod n` is canonically the quotient ring
`ℤ ⧸ Ideal.span {(n : ℤ)}` of `ℤ` by the principal ideal `nℤ`, via the ring isomorphism
`Int.quotientSpanNatEquivZMod n`. -/
#check (Int.quotientSpanNatEquivZMod : ∀ n : ℕ, ℤ ⧸ Ideal.span {(n : ℤ)} ≃+* ZMod n)

/- Example 7.5.5: composing this isomorphism with the residue-class map
`Ideal.Quotient.mk (Ideal.span {(n : ℤ)})` yields the canonical cast
`Int.castRingHom (ZMod n)`, so the residue class of `a : ℤ` maps to the class of `a` in `ZMod n`. -/
#check (Int.quotientSpanNatEquivZMod_comp_Quotient_mk :
  ∀ n : ℕ, (Int.quotientSpanNatEquivZMod n : _ →+* _).comp
      (Ideal.Quotient.mk (Ideal.span {(n : ℤ)})) =
    Int.castRingHom (ZMod n))
