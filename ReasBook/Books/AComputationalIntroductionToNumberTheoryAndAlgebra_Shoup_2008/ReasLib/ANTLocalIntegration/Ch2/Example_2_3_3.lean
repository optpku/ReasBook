/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_3_1_MulInverse
public import Mathlib.Data.ZMod.Basic

/-!
# Example 2.3.3: inverses modulo `15`

Reading off Example 2.2, the inverses modulo `15` of `2` and `4` are `8` and `4` respectively,
while `3`, `5`, and `6` have no modular inverse modulo `15`. The canonical inverse
representative is `Int.ModEq.invValue 15`, and absence of an inverse is expressed through
`Int.ModEq.IsMulInverse` quantified over all integer representatives, together with the
corresponding residue-ring form in `ZMod 15`.
-/

public section

open Int

/-- Example 2.3.3 (1): the inverse of `2` modulo `15` is `8`, i.e. the canonical representative
`Int.ModEq.invValue 15 2` equals `8`. -/
theorem two_invValue : Int.ModEq.invValue 15 2 = 8 := sorry

/-- Example 2.3.3 (2): the inverse of `4` modulo `15` is `4`, i.e. the canonical representative
`Int.ModEq.invValue 15 4` equals `4`. -/
theorem four_invValue : Int.ModEq.invValue 15 4 = 4 := sorry

/-- Example 2.3.3 (3): `3` has no modular inverse modulo `15`, in the sense that no integer `z`
satisfies `IsMulInverse 3 z 15`. -/
theorem no_inverse_three : ∀ z : ℤ, ¬ Int.ModEq.IsMulInverse 3 z 15 := sorry

/-- Example 2.3.3 (4): `5` has no modular inverse modulo `15`, in the sense that no integer `z`
satisfies `IsMulInverse 5 z 15`. -/
theorem no_inverse_five : ∀ z : ℤ, ¬ Int.ModEq.IsMulInverse 5 z 15 := sorry

/-- Example 2.3.3 (5): `6` has no modular inverse modulo `15`, in the sense that no integer `z`
satisfies `IsMulInverse 6 z 15`. -/
theorem no_inverse_six : ∀ z : ℤ, ¬ Int.ModEq.IsMulInverse 6 z 15 := sorry

/-- Residue-ring form of Example 2.3.3 (1): `2 * 8 = 1` in `ZMod 15`. -/
theorem two_mul_zmod_inv_eq_one : (2 : ZMod 15) * 8 = 1 := sorry

/-- Residue-ring form of Example 2.3.3 (2): `4 * 4 = 1` in `ZMod 15`. -/
theorem four_mul_zmod_inv_eq_one : (4 : ZMod 15) * 4 = 1 := sorry

/-- Residue-ring form of Example 2.3.3 (3): `3` is not invertible in `ZMod 15`, i.e. no class
`z` satisfies `3 * z = 1`. -/
theorem no_zmod_inverse_three : ∀ z : ZMod 15, (3 : ZMod 15) * z ≠ 1 := sorry

/-- Residue-ring form of Example 2.3.3 (4): `5` is not invertible in `ZMod 15`, i.e. no class
`z` satisfies `5 * z = 1`. -/
theorem no_zmod_inverse_five : ∀ z : ZMod 15, (5 : ZMod 15) * z ≠ 1 := sorry

/-- Residue-ring form of Example 2.3.3 (5): `6` is not invertible in `ZMod 15`, i.e. no class
`z` satisfies `6 * z = 1`. -/
theorem no_zmod_inverse_six : ∀ z : ZMod 15, (6 : ZMod 15) * z ≠ 1 := sorry

end
