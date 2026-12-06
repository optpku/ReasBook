/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Example_2_3_4_LinearCongruence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Example_2_3_4_SolutionSet

/-!
# Example 2.3.4: solving the linear congruence `a * z ≡ b (mod n)`

The congruence is mathlib's `Int.ModEq`, with `[ZMOD n]` notation, whose multiplicative form on
products is `a * z ≡ b [ZMOD n]`. The reduced congruence and its coprimality, the solvability
criterion, and the in-range representative live in the sibling foundation module
`Ch2.Example_2_3_4_LinearCongruence`; the enumerated progression of in-range solutions lives in
`Ch2.Example_2_3_4_SolutionSet`. The `#check` block below exposes its atomic source-facing
readings as checks of those reusable declarations.
-/

/-
Example 2.3.4. Let `a, b, n ∈ ℤ` with `n > 0`. The solutions of `a * z ≡ b (mod n)`
are described via modular inverses.

- If `Int.gcd a n = 1`, with `t = a⁻¹ mod n` and `z₀ = t * b mod n`, then `z₀` is the unique
  solution in `{0, …, n - 1}`.
- In general, with `d = Int.gcd a n`, the congruence has a solution iff `d ∣ b`.
- If `d ∣ b`, setting `a' = a / d`, `b' = b / d`, `n' = n / d`, one has
  `a * z ≡ b (mod n)` iff `a' * z ≡ b' (mod n')` for all `z`, and `Int.gcd a' n' = 1`.
- If `d ∣ b`, with `t = (a')⁻¹ mod n'` and `z₀ = t * b' mod n'`, the solutions of
  `a * z ≡ b (mod n)` in `{0, …, n - 1}` are the `d` integers
  `z₀, z₀ + n', …, z₀ + (d - 1) * n'`.

The canonical and project owners, in source-clause order:
-/
#check Int.ModEq
#check Int.modEq_iff_dvd
#check Int.gcd_dvd_iff
#check Int.existsUnique_equiv
#check Int.ModEq.coprimeInverseValue
#check Int.ModEq.coprimeInverseValue_spec
#check Int.ModEq.coprime_inverse_value_isUniqueSolution
#check Int.ModEq.solvable_iff_gcd_dvd
#check Int.ModEq.mul_modEq_iff_div_gcd
#check Int.ModEq.gcd_div_coprime
#check Int.ModEq.solutionSetBase
#check Int.ModEq.solutionSetBase_mem_range
#check Int.ModEq.solutionSet
#check Int.ModEq.solutionSet_eq_progression
#check Int.ModEq.mem_solutionSet_iff
