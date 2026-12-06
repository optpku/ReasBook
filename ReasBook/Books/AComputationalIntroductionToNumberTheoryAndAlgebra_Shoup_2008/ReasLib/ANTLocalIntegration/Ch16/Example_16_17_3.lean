/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_17_1_NegThree

/-!
# Units of `ℤ[√-3]`

The integral domain `ℤ[√-3]`, modelled by mathlib's coefficient ring `Zsqrtd (-3)`,
has only the units `±1`. The source's norm argument is recorded atomically: the
norm formula `a ^ 2 + 3 * b ^ 2` on coefficients and the criterion that norm-one
elements are exactly `±1`, together with a bridge to the complex subring model.
-/

open Example16_17_1

public section

/-- Example 16.17.3: the only units of `ℤ[√-3]` are `±1`. -/
theorem example_16_17_3_units (z : Zsqrtd (-3)) : IsUnit z ↔ z = 1 ∨ z = -1 :=
  units z

/-- The norm of `a + b * √-3` is the non-negative integer `a ^ 2 + 3 * b ^ 2`. -/
theorem example_16_17_3_norm_eq (a b : ℤ) :
    Zsqrtd.norm (⟨a, b⟩ : Zsqrtd (-3)) = a ^ 2 + 3 * b ^ 2 :=
  norm_eq a b

/-- An element of `ℤ[√-3]` has norm one exactly when it is `±1`. -/
theorem example_16_17_3_norm_eq_one_iff (z : Zsqrtd (-3)) :
    z.norm = 1 ↔ z = 1 ∨ z = -1 :=
  sorry

/-- Example 16.17.3 in the complex-subring model: a unit of the subring
`ℤ[√-3] ⊆ ℂ` has coefficient-model representative `±1`. -/
theorem example_16_17_3_complex_units (z : Zsqrtd (-3)) (hz : IsUnit (toSubring z)) :
    z = 1 ∨ z = -1 :=
  sorry

end
