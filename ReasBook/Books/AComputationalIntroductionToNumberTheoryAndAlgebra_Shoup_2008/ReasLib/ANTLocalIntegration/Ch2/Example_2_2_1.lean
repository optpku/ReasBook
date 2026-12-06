/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

public section

namespace Int.ModEq

/-- Example 2.2.1: an integer `z` satisfies `3 * z + 4 ≡ 6 [ZMOD 7]` if and only if
`z ≡ 3 [ZMOD 7]`. -/
theorem example_2_2_1_solution_iff (z : ℤ) :
    3 * z + 4 ≡ 6 [ZMOD 7] ↔ z ≡ 3 [ZMOD 7] :=
  sorry

/-- Example 2.2.1 (2): the integer solutions of `3 * z + 4 ≡ 6 [ZMOD 7]` are precisely the
arithmetic progression `…, -18, -11, -4, 3, 10, 17, 24, …`, that is, `z = 3 + 7 * k` for some
`k : ℤ`. -/
theorem example_2_2_1_solutions_eq_add_mul (z : ℤ) :
    3 * z + 4 ≡ 6 [ZMOD 7] ↔ ∃ k : ℤ, z = 3 + 7 * k :=
  sorry

end Int.ModEq
