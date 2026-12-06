/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Real.Basic

/-!
# Example 7.2.20: `ℚ ≤ ℝ ≤ ℂ` as a chain of subfields

Shoup, Example 7.2.20: `ℚ` is a subfield of `ℝ`, which in turn is a subfield of `ℂ`.
The concrete subfields are the ranges of the canonical ring inclusions
`Rat.castHom ℝ : ℚ →+* ℝ` and `Complex.ofRealHom : ℝ →+* ℂ`.
-/

public section

namespace Ch7

/-- The subfield of `ℝ` consisting of the rationals, realized as the range of the canonical
inclusion `Rat.castHom ℝ : ℚ →+* ℝ`. -/
noncomputable def ratSubfieldReal : Subfield ℝ :=
  (Rat.castHom ℝ).fieldRange

/-- The subfield of `ℂ` consisting of the real numbers, realized as the range of the canonical
inclusion `Complex.ofRealHom : ℝ →+* ℂ`. -/
noncomputable def realSubfieldComplex : Subfield ℂ :=
  Complex.ofRealHom.fieldRange

/-- The real subfield of `ℂ` is itself a field: the source's "subfield" condition, obtained from
mathlib's canonical `SubfieldClass.toField` instance. -/
noncomputable instance realSubfieldComplex_isField : Field realSubfieldComplex :=
  inferInstance

/-- The subfield of `ℂ` consisting of the rationals, obtained as the image of
`ratSubfieldReal` under the inclusion `ℝ →+* ℂ`. -/
noncomputable def ratSubfieldComplex : Subfield ℂ :=
  ratSubfieldReal.map Complex.ofRealHom

/-- Membership in `ratSubfieldReal`: a real number is rational exactly when it is the image of
a rational number under the canonical inclusion `ℚ → ℝ`. -/
theorem mem_ratSubfieldReal_iff (x : ℝ) :
    x ∈ ratSubfieldReal ↔ ∃ q : ℚ, (q : ℝ) = x :=
  sorry

/-- Membership in `realSubfieldComplex`: a complex number is real exactly when it is the image
of a real number under the canonical inclusion `ℝ → ℂ`. -/
theorem mem_realSubfieldComplex_iff (z : ℂ) :
    z ∈ realSubfieldComplex ↔ ∃ x : ℝ, (x : ℂ) = z :=
  sorry

/-- Membership in `ratSubfieldComplex`: a complex number lies in the rational subfield exactly
when it is the image of a rational number under the canonical inclusion `ℚ → ℂ`. -/
theorem mem_ratSubfieldComplex_iff (z : ℂ) :
    z ∈ ratSubfieldComplex ↔ ∃ q : ℚ, (q : ℂ) = z :=
  sorry

/-- **Example 7.2.20 (1)**: `ℚ` is a subfield of `ℝ`. Concretely, the rational subfield
`Rat.castHom ℝ`.fieldRange` of `ℝ` is the image of the canonical embedding `ℚ → ℝ`, and
`Rat.castHom ℝ` is injective, so `ℚ` sits inside `ℝ` as a subfield. -/
theorem example_7_2_20_ratCastHom_injective : Function.Injective (Rat.castHom ℝ) :=
  sorry

/-- **Example 7.2.20 (2)**: `ℝ` is a subfield of `ℂ`. Concretely, the real subfield
`Complex.ofRealHom.fieldRange` of `ℂ` is the image of the canonical embedding `ℝ → ℂ`, and
`Complex.ofRealHom` is injective, so `ℝ` sits inside `ℂ` as a subfield. -/
theorem example_7_2_20_ofRealHom_injective : Function.Injective Complex.ofRealHom :=
  sorry

/-- The canonical embedding of `ℚ` into `ℝ` has exactly
`ratSubfieldReal` as its range. -/
theorem ratSubfieldReal_eq_range : ratSubfieldReal = (Rat.castHom ℝ).fieldRange :=
  sorry

/-- The canonical embedding of `ℝ` into `ℂ` has exactly
`realSubfieldComplex` as its range. -/
theorem realSubfieldComplex_eq_range : realSubfieldComplex = Complex.ofRealHom.fieldRange :=
  sorry

/-- Compatibility bridge: the rationals inside `ℂ` are exactly the range of the composite
inclusion `ℚ → ℝ → ℂ`, i.e. the image of `ℚ` under the complex coercion. -/
theorem ratSubfieldComplex_coe_eq_range :
    (ratSubfieldComplex : Set ℂ) = Set.range (fun q : ℚ ↦ (q : ℂ)) :=
  sorry

end Ch7
