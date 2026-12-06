/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The concrete subring `ℤ ≤ ℚ`

The source's concrete subset `ℤ ⊆ ℚ` is the image of the canonical ring embedding
`Int.castRingHom ℚ : ℤ →+* ℚ`, obtained explicitly as `(Int.castRingHom ℚ).range` rather than by an
existential choice.
-/

public section

namespace Ch7

/-- The concrete subring `ℤ` of `ℚ`: `intSubringRat : Subring ℚ := (Int.castRingHom ℚ).range`, the
image of the canonical ring embedding `Int.castRingHom ℚ : ℤ →+* ℚ`. -/
noncomputable def intSubringRat : Subring ℚ :=
  (Int.castRingHom ℚ).range

/-- The subring `ℤ ≤ ℚ` is exactly the range of the canonical embedding
`Int.castRingHom ℚ : ℤ →+* ℚ`. -/
theorem intSubringRat_eq_range : intSubringRat = (Int.castRingHom ℚ).range :=
  sorry

/-- Membership in `intSubringRat`: a rational `x` is the image of an integer. -/
theorem mem_intSubringRat_iff (x : ℚ) :
    x ∈ intSubringRat ↔ ∃ n : ℤ, (n : ℚ) = x :=
  sorry

/-- The inclusion `ℤ → ℚ` is injective, so `intSubringRat` is a faithful copy of `ℤ` inside `ℚ`
and not a collapsed image. -/
theorem intSubringRat_injective : Function.Injective (Int.castRingHom ℚ) :=
  sorry

end Ch7

end
