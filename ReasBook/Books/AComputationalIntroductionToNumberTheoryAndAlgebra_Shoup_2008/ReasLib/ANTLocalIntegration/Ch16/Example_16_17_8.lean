/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Tactic.Ring

public section

open Polynomial

/-- Example 16.17.8: the rational polynomial `f = (3/5)X^2 + 9X + 3/2` from Example 16.17.8. -/
noncomputable def rationalContentClearedExample : Polynomial ℚ :=
  C (3 / 5 : ℚ) * X ^ 2 + C (9 : ℚ) * X + C (3 / 2 : ℚ)

/-- The integer polynomial underlying `f' = 2X^2 + 30X + 5` from Example 16.17.8. -/
noncomputable def integerPrimitiveScalarExample : Polynomial ℤ :=
  C (2 : ℤ) * X ^ 2 + C (30 : ℤ) * X + C (5 : ℤ)

/-- Example 16.17.8 (1): `f = (3/5)X^2 + 9X + 3/2` in `ℚ[X]` factors as
`f = (3/10) f'` with `f' = 2X^2 + 30X + 5 ∈ ℤ[X]`. -/
theorem rationalContentClearedExample_eq :
    rationalContentClearedExample =
      C (3 / 10 : ℚ) * map (Int.castRingHom ℚ) integerPrimitiveScalarExample := sorry

/-- Example 16.17.8 (2): `f' = 2X^2 + 30X + 5 ∈ ℤ[X]` is primitive. -/
theorem integerPrimitiveScalarExample_isPrimitive :
    integerPrimitiveScalarExample.IsPrimitive := sorry
