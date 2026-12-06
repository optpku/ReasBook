/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Example 2.11.1: the first values of the Möbius function

The source lists the values `μ 1 = 1`, `μ 2 = -1`, `μ 3 = -1`, `μ 4 = 0`, `μ 5 = -1`,
`μ 6 = 1` of the Möbius function on the positive integers. Mathlib owns `μ` as
`ArithmeticFunction.moebius : ArithmeticFunction ℤ`; the labeled theorem below records the
displayed table verbatim. The individual entries are consequences of
`moebius_apply_one`, `moebius_apply_prime`, `moebius_eq_zero_of_not_squarefree`, and
`moebius_apply_of_squarefree`.
-/

public section

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Example 2.11.1: the Möbius function `μ` takes the values
`μ 1 = 1`, `μ 2 = -1`, `μ 3 = -1`, `μ 4 = 0`, `μ 5 = -1`, and `μ 6 = 1`. -/
theorem ArithmeticFunction.example_2_11_1 :
    μ 1 = 1 ∧ μ 2 = -1 ∧ μ 3 = -1 ∧ μ 4 = 0 ∧ μ 5 = -1 ∧ μ 6 = 1 := sorry
