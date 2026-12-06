/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs

public section

open Function

namespace Ch16.ratCopies

/-! ## Rational copies in characteristic-zero fields -/

/-- Exercise 16.6.1 (1): a field `F` of characteristic zero contains a faithful
copy of `ℚ`, in the sense that the canonical rational cast
`Rat.castHom F : ℚ →+* F` is injective. -/
theorem castHom_injective (F : Type u) [Field F] [CharZero F] :
    Function.Injective (Rat.castHom F) := sorry

/-- Exercise 16.6.1 (2): the image of `ℚ` under the canonical cast
`Rat.castHom F` is a subfield of a characteristic-zero field `F` isomorphic to
`ℚ`, via `RingHom.rangeRestrictFieldEquiv`. -/
noncomputable def castHom_fieldRange_ringEquiv (F : Type u) [Field F] [CharZero F] :
    ℚ ≃+* (Rat.castHom F).fieldRange :=
  RingHom.rangeRestrictFieldEquiv (Rat.castHom F)

/-- The canonical copy of `ℚ` inside a characteristic-zero field `F` is the
field range of `Rat.castHom F`, whose elements are exactly the rational casts. -/
theorem castHom_fieldRange_eq_range (F : Type u) [Field F] [CharZero F] :
    ((Rat.castHom F).fieldRange : Set F) = Set.range (fun q : ℚ ↦ (q : F)) :=
  RingHom.coe_fieldRange (Rat.castHom F)

/-- Membership in the canonical copy of `ℚ` inside a characteristic-zero field
`F`: an element lies in `(Rat.castHom F).fieldRange` exactly when it is the
image of a rational number. -/
theorem mem_castHom_fieldRange_iff (F : Type u) [Field F] [CharZero F] (y : F) :
    y ∈ (Rat.castHom F).fieldRange ↔ ∃ q : ℚ, (q : F) = y :=
  RingHom.mem_fieldRange

end Ch16.ratCopies
