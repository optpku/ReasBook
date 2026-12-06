/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.FieldTheory.Minpoly.Field
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_9_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_9_3_PowerBasis
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt

/-!
# Example 16.10.1: the extensions `ℚ[√2]` and `ℚ[∛2]`

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*), continuing Example 16.9.3: `Real.sqrt 2` and `realCbrt 2` are algebraic over
`ℚ`; `ℚ[√2]` and `ℚ[∛2]` are extension fields of `ℚ` of degree `2` and `3`, hence finite and
algebraic extensions; since their degrees are prime, they have no subfields other than themselves
and `ℚ`; and any non-rational `α` in either field generates the whole field.

The source notation `ℚ[α]` is the subfield `IntermediateField.adjoin ℚ ({α} : Set ℝ)` of `ℝ`,
and the extension degree `(E : ℚ)` is `Module.finrank ℚ E`. The source's `ℚ[α]` is a field, so
all field-theoretic statements use the `IntermediateField` owner directly.
-/

@[expose] public section

open Polynomial IntermediateField

namespace Ch16

/-- Example 16.10.1 (1): `Real.sqrt 2` is algebraic over `ℚ`. -/
theorem example_16_10_1_sqrt_two_isAlgebraic : IsAlgebraic ℚ (Real.sqrt 2) := sorry

/-- Example 16.10.1 (2): the real cube root of `2` is algebraic over `ℚ`. -/
theorem example_16_10_1_cbrt_two_isAlgebraic :
    IsAlgebraic ℚ (Exercise_16_10_3.realCbrt 2) := sorry

/-- Example 16.10.1 (3): `ℚ[√2]` has degree `2` over `ℚ`. -/
theorem example_16_10_1_sqrt_two_finrank :
    Module.finrank ℚ (adjoin ℚ ({Real.sqrt 2} : Set ℝ)) = 2 := sorry

/-- Example 16.10.1 (4): `ℚ[∛2]` has degree `3` over `ℚ`. -/
theorem example_16_10_1_cbrt_two_finrank :
    Module.finrank ℚ (adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ)) = 3 := sorry

/-- Example 16.10.1 (5): `ℚ[√2]` is a finite extension of `ℚ`. -/
theorem example_16_10_1_sqrt_two_finite :
    Module.Finite ℚ (adjoin ℚ ({Real.sqrt 2} : Set ℝ)) := sorry

/-- Example 16.10.1 (6): `ℚ[∛2]` is a finite extension of `ℚ`. -/
theorem example_16_10_1_cbrt_two_finite :
    Module.Finite ℚ (adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ)) := sorry

/-- Example 16.10.1 (7): `ℚ[√2]` is an algebraic extension of `ℚ`. -/
theorem example_16_10_1_sqrt_two_isAlgebraicExtension :
    Algebra.IsAlgebraic ℚ (adjoin ℚ ({Real.sqrt 2} : Set ℝ)) := sorry

/-- Example 16.10.1 (8): `ℚ[∛2]` is an algebraic extension of `ℚ`. -/
theorem example_16_10_1_cbrt_two_isAlgebraicExtension :
    Algebra.IsAlgebraic ℚ (adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ)) := sorry

/-- Example 16.10.1 (9): every subfield of `ℚ[√2]` is `ℚ` or `ℚ[√2]`, since the degree `2` is
prime. -/
theorem example_16_10_1_sqrt_two_no_intermediate
    (K : IntermediateField ℚ (adjoin ℚ ({Real.sqrt 2} : Set ℝ))) : K = ⊥ ∨ K = ⊤ :=
  sorry

/-- Example 16.10.1 (10): every subfield of `ℚ[∛2]` is `ℚ` or `ℚ[∛2]`, since the degree `3` is
prime. -/
theorem example_16_10_1_cbrt_two_no_intermediate
    (K : IntermediateField ℚ (adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ))) :
    K = ⊥ ∨ K = ⊤ :=
  sorry

/-- Example 16.10.1 (11): a non-rational element `α` of `ℚ[√2]` generates `ℚ[√2]` over `ℚ`. -/
theorem example_16_10_1_sqrt_two_generator
    (α : adjoin ℚ ({Real.sqrt 2} : Set ℝ)) (hα : α ∉ (⊥ : IntermediateField ℚ _)) :
    adjoin ℚ ({α} : Set _) = ⊤ :=
  sorry

/-- Example 16.10.1 (12): a non-rational element `α` of `ℚ[∛2]` generates `ℚ[∛2]` over `ℚ`. -/
theorem example_16_10_1_cbrt_two_generator
    (α : adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ))
    (hα : α ∉ (⊥ : IntermediateField ℚ _)) :
    adjoin ℚ ({α} : Set _) = ⊤ :=
  sorry

end Ch16
