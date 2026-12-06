/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Example 16.17.9: irreducible factors of `4X ^ 2 + 2X - 2`

Over `ℤ[X]` the polynomial `4X ^ 2 + 2X - 2` factors as `2 * (2X - 1) * (X + 1)`
with all three factors irreducible, whereas over `ℚ[X]` it factors as
`4 * (X - 1/2) * (X + 1)` with `4` a unit and the two linear factors irreducible.
-/

public section

open Polynomial

/-- Example 16.17.9 (1): over `ℤ[X]`, `4X ^ 2 + 2X - 2 = 2 * (2X - 1) * (X + 1)`. -/
theorem int_factorization :
    (2 : Polynomial ℤ) * (2 * X - 1) * (X + 1) = 4 * X ^ 2 + 2 * X - 2 := sorry

/-- Example 16.17.9 (2): the constant factor `2` is irreducible in `ℤ[X]`. -/
theorem int_two_irreducible : Irreducible (2 : Polynomial ℤ) := sorry

/-- Example 16.17.9 (3): the factor `2X - 1` is irreducible in `ℤ[X]`. -/
theorem int_twoX_sub_one_irreducible : Irreducible (2 * X - 1 : Polynomial ℤ) := sorry

/-- Example 16.17.9 (4): the factor `X + 1` is irreducible in `ℤ[X]`. -/
theorem int_X_add_one_irreducible : Irreducible (X + 1 : Polynomial ℤ) := sorry

/-- Example 16.17.9 (5): over `ℚ[X]`, the image of `4X ^ 2 + 2X - 2` factors as
`4 * (X - 1/2) * (X + 1)`. -/
theorem rat_factorization :
    Polynomial.map (Int.castRingHom ℚ) ((4 * X ^ 2 + 2 * X - 2 : Polynomial ℤ)) =
      4 * (X - C ((1 : ℚ) / 2)) * (X + 1) := sorry

/-- Example 16.17.9 (6): the constant factor `4` is a unit in `ℚ[X]`. -/
theorem rat_four_isUnit : IsUnit (4 : Polynomial ℚ) := sorry

/-- Example 16.17.9 (7): the factor `X - 1/2` is irreducible in `ℚ[X]`. -/
theorem rat_X_sub_half_irreducible : Irreducible (X - C ((1 : ℚ) / 2) : Polynomial ℚ) := sorry

/-- Example 16.17.9 (8): the factor `X + 1` is irreducible in `ℚ[X]`. -/
theorem rat_X_add_one_irreducible : Irreducible (X + 1 : Polynomial ℚ) := sorry

/- Example 16.17.9 canonical anchors: the example uses the canonical owners
`Irreducible`, `Polynomial.isUnit_iff`, and the Gauss-lemma bridge between
irreducibility in `ℤ[X]` and in `ℚ[X]`. -/
#check @isUnit_iff
#check @IsPrimitive.Int.irreducible_iff_irreducible_map_cast
#check @Irreducible

end
