/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

public section

namespace Int.ModEq

/-- Exercise 2.2.1: an integer `z` is a solution of the worked congruence `3 * z + 4 ≡ 6 (mod 7)`
exactly when `z ≡ 3 (mod 7)`. -/
theorem exercise_2_2_1_solution_iff (z : ℤ) :
    3 * z + 4 ≡ 6 [ZMOD 7] ↔ z ≡ 3 [ZMOD 7] :=
  sorry

/-- Exercise 2.2.1 (2): the solutions of `3 * z + 4 ≡ 6 (mod 7)` are exactly the arithmetic
progression `…, -18, -11, -4, 3, 10, 17, 24, …` of the source, i.e. `z = 3 + 7 * k` for some
`k : ℤ`. -/
theorem exercise_2_2_1_solutions_eq_add_mul (z : ℤ) :
    3 * z + 4 ≡ 6 [ZMOD 7] ↔ ∃ k : ℤ, z = 3 + 7 * k :=
  sorry

/-- The adjacent printed Exercise 2.3, omitted when the Job repeated
the end of Example 2.1 in this slot. -/
theorem exercise_2_2_1_modEq_iff_emod_eq {a b n : ℤ} (_hn : 0 < n) :
    a ≡ b [ZMOD n] ↔ a % n = b % n :=
  Iff.rfl

end Int.ModEq
