/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Image isomorphisms for the canonical integer map `ℤ → R`

For a ring `R` and `ρ = Int.castRingHom R`, these are the explicit image isomorphisms
`Im ρ ≃+* ℤ` (zero kernel) and `Im ρ ≃+* ZMod n` (`Ker ρ = nℤ`, `n > 0`) used in
Example 7.6.14. They are deterministic data, built by composing the first isomorphism
theorem `RingHom.quotientKerEquivRange` with `Ideal.quotEquivOfEq` and the residue
identification `Int.quotientSpanNatEquivZMod`.
-/

@[expose] public section

namespace Ch7

universe u

/-- The image isomorphism `Im ρ ≃+* ℤ` in the zero-kernel case: the inverse of
`RingHom.quotientKerEquivRange` followed by `ℤ ⧸ ⊥ ≃+* ℤ ⧸ 0ℤ ≃+* ZMod 0 = ℤ`. -/
noncomputable def example_7_6_14_imageEquivInt (R : Type u) [Ring R]
    (h : RingHom.ker (Int.castRingHom R) = ⊥) : (Int.castRingHom R).range ≃+* ℤ :=
  (RingHom.quotientKerEquivRange (Int.castRingHom R)).symm.trans
    ((Ideal.quotEquivOfEq h).trans ((Ideal.quotEquivOfEq
      (Ideal.span_singleton_eq_bot.mpr rfl : Ideal.span ({(0 : ℤ)} : Set ℤ) = ⊥)).symm.trans
      (Int.quotientSpanNatEquivZMod 0)))

/-- `Im ρ ≃+* ZMod n` when `Ker ρ = nℤ` with `n > 0`: the inverse of
`RingHom.quotientKerEquivRange` followed by `ℤ ⧸ Ker ρ ≃+* ℤ ⧸ nℤ` and the residue
isomorphism `ℤ ⧸ nℤ ≃+* ZMod n`. The positivity `0 < n` assumed in the source is not
needed for the quotient computation, so it is not a parameter here. -/
noncomputable def example_7_6_14_imageEquivZMod (R : Type u) [Ring R] (n : ℕ)
    (h : RingHom.ker (Int.castRingHom R) = Ideal.span ({(n : ℤ)} : Set ℤ)) :
    (Int.castRingHom R).range ≃+* ZMod n :=
  (RingHom.quotientKerEquivRange (Int.castRingHom R)).symm.trans
    ((Ideal.quotEquivOfEq h).trans (Int.quotientSpanNatEquivZMod n))

end Ch7
