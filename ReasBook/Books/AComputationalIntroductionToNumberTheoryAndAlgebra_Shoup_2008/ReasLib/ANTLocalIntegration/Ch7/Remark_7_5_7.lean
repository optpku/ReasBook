/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_5_7

/-! The multiplication and unit-group observations at the end of
Example 7.40 for the named elements of the four-element field. -/

@[expose] public section
namespace Ch7
open Example_7_5_7

theorem remark_7_5_7_mul_identity (x : E) : e01 * x = x :=
  example_7_5_7_e01_mul_left x

theorem remark_7_5_7_mul_identity_right (x : E) : x * e01 = x :=
  example_7_5_7_e01_mul_right x

theorem remark_7_5_7_exists_inverse (x : E) (hx : x ≠ 0) :
    ∃ y : E, x * y = e01 ∧ y * x = e01 := by
  have h : e01 = (1 : E) := by
    simpa only [mul_one] using remark_7_5_7_mul_identity (1 : E)
  rw [h]
  exact ⟨x⁻¹, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx⟩

theorem remark_7_5_7_field : Nonempty (Field E) :=
  ⟨Example_7_5_7.instField⟩

theorem remark_7_5_7_units_cyclic : IsCyclic Eˣ :=
  example_7_5_7_units_isCyclic

theorem remark_7_5_7_orders :
    orderOf (Units.mk0 e10 example_7_5_7_e10_ne_zero) = 3 ∧
    orderOf (Units.mk0 e11 example_7_5_7_e11_ne_zero) = 3 :=
  ⟨example_7_5_7_e10_orderOf, example_7_5_7_e11_orderOf⟩

end Ch7
