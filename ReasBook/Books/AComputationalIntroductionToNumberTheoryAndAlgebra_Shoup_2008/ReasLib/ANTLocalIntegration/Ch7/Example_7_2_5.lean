/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Example 7.2.5: `ℂ` is a field via the norm inverse

Shoup, Example 7.14 (carried under this item's label `Example 7.2.5`): for a non-zero
`α = a + b * Complex.I ∈ ℂ` with `a b : ℝ`, the norm `c := Complex.normSq α = a ^ 2 + b ^ 2` is
positive; the complex number `starRingEnd ℂ α * (normSq α)⁻¹ = (a * c⁻¹) + (-b * c⁻¹) * Complex.I`
is the multiplicative inverse of `α`, since
`α * starRingEnd ℂ α * (normSq α)⁻¹ = (α * starRingEnd ℂ α) * c⁻¹ = 1`; hence every non-zero element
of `ℂ` is a unit and `ℂ` is a field.

Translation: the source's norm `N(α)` is mathlib's canonical `Complex.normSq`, conjugation is
`starRingEnd ℂ`, and `ᾱ c⁻¹` is `starRingEnd ℂ α * ((Complex.normSq α)⁻¹ : ℂ)`. The individual
clauses of the computation become the atomic bridge lemmas `example_7_2_5_*`, each a thin
source-facing spelling of shipped `Complex`/`IsField`/`IsUnit` API (`Complex.normSq_mk`,
`Complex.normSq_add_mul_I`, `Complex.inv_def`, `Complex.inv_re`, `Complex.inv_im`,
`Complex.mul_inv_cancel`, `isUnit_iff_ne_zero`, `Field.toIsField`). No new owner is introduced:
`ℂ`, `normSq`, the inverse, unit-ness, and the field structure are all owned by mathlib.
-/

public section

namespace Ch7

/-- Example 7.2.5 (1): for `α = a + b * Complex.I` with `a b : ℝ`, if `α` is non-zero (i.e.
`a ≠ 0` or `b ≠ 0`) then the norm `c := Complex.normSq α = a * a + b * b` is positive. -/
theorem example_7_2_5_norm_pos (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : 0 < a * a + b * b :=
  sorry

/-- Example 7.2.5 (2): the source's `α = a + b * Complex.I` with `N(α) = a ^ 2 + b ^ 2`, in the
coordinates used by the source (`Complex.normSq_add_mul_I`). -/
theorem example_7_2_5_normSq_add_mul_I (a b : ℝ) :
    Complex.normSq (a + b * Complex.I) = a ^ 2 + b ^ 2 :=
  sorry

/-- Example 7.2.5 (3): the inverse of a complex number is its conjugate scaled by the inverse
norm, `α⁻¹ = starRingEnd ℂ α * ((Complex.normSq α)⁻¹ : ℂ)`. This is the source's `ᾱ c⁻¹` with
`c = Complex.normSq α`; it is the canonical `Complex.inv_def` stated as a source-facing bridge. -/
theorem example_7_2_5_inv_eq_conj_mul_inv_normSq (α : ℂ) :
    α⁻¹ = starRingEnd ℂ α * ((Complex.normSq α)⁻¹ : ℂ) :=
  sorry

/-- Example 7.2.5 (4): the coordinate formula for the inverse of `α = ⟨a, b⟩`, namely
`α⁻¹ = (a * c⁻¹) + (-b * c⁻¹) * Complex.I` with `c = a * a + b * b`. This is the source's
`ᾱ c⁻¹ = (a c⁻¹) + (-b c⁻¹) i`, a `c⁻¹`-scaled spelling of `Complex.inv_re`/`Complex.inv_im`;
it holds without any non-zero hypothesis on `α`. -/
theorem example_7_2_5_inv_re_im (a b : ℝ) :
    (⟨a, b⟩ : ℂ)⁻¹ = (a * (a * a + b * b)⁻¹ : ℂ) + (-b * (a * a + b * b)⁻¹ : ℂ) * Complex.I :=
  sorry

/-- Example 7.2.5 (5): for a non-zero `α = ⟨a, b⟩`, the product `α * (starRingEnd ℂ α * (normSq α)⁻¹)`
equals `1`, the source's `α * ᾱ c⁻¹ = 1`; a concretization of `Complex.mul_inv_cancel` with the
non-zero hypothesis `a ≠ 0 ∨ b ≠ 0` made explicit. -/
theorem example_7_2_5_mul_inv_eq_one (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    (⟨a, b⟩ : ℂ) * (starRingEnd ℂ ⟨a, b⟩ * ((Complex.normSq ⟨a, b⟩)⁻¹ : ℂ)) = 1 :=
  sorry

/-- Example 7.2.5 (6): every non-zero element of `ℂ` is a unit, the source's conclusion, stated
through `IsUnit`. -/
theorem example_7_2_5_nonzero_isUnit (α : ℂ) (h : α ≠ 0) : IsUnit α :=
  sorry

/-- Example 7.2.5 (7): the field-level equivalence behind the source's unit claim, `α` is a unit
if and only if `α ≠ 0`, stated via `isUnit_iff_ne_zero`. -/
theorem example_7_2_5_isUnit_iff_ne_zero (α : ℂ) : IsUnit α ↔ α ≠ 0 :=
  sorry

/-- Example 7.2.5 (8): `ℂ` is a field, the source's final conclusion, stated through the
data-free `IsField` predicate; the canonical data owner remains `Complex.instField`. -/
theorem example_7_2_5_isField : IsField ℂ :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Example 7.2.5, plus the source-facing bridge lemmas.
#check @Complex.normSq
#check @Complex.normSq_mk
#check @Complex.normSq_add_mul_I
#check @Complex.normSq_pos
#check @Complex.inv_def
#check @Complex.inv_re
#check @Complex.inv_im
#check @Complex.mul_inv_cancel
#check @Complex.instField
#check @isUnit_iff_ne_zero
#check @Field.toIsField
#check @Ch7.example_7_2_5_norm_pos
#check @Ch7.example_7_2_5_normSq_add_mul_I
#check @Ch7.example_7_2_5_inv_eq_conj_mul_inv_normSq
#check @Ch7.example_7_2_5_inv_re_im
#check @Ch7.example_7_2_5_mul_inv_eq_one
#check @Ch7.example_7_2_5_nonzero_isUnit
#check @Ch7.example_7_2_5_isUnit_iff_ne_zero
#check @Ch7.example_7_2_5_isField
