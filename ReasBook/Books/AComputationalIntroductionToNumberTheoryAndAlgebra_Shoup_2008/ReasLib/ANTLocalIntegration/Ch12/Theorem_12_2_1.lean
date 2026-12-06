/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Theorem 12.2.1 (Shoup, §12.2 "The Jacobi symbol", numbered 12.5 in the source)

For odd positive integers `m`, `n` and all integers `a`, `b`, the Jacobi symbol
`jacobiSym : ℤ → ℕ → ℤ` (written `J(a | n)`) satisfies the six clauses of the source theorem:
multiplicativity in each argument, congruence invariance in the numerator, the values at `-1`
and `2`, and quadratic reciprocity with the signed exponent `(m - 1) / 2 * ((n - 1) / 2)`.

Translation dictionary: `J(a | n)` is `jacobiSym a n`; "`a ≡ b (mod n)`" is `a ≡ b [ZMOD (n : ℤ)]`;
oddness of `m`, `n` is the explicit hypothesis `Odd m`, `Odd n`. The source exponents
`(n - 1) / 2`, `(n ^ 2 - 1) / 8` and `(m - 1) / 2 * ((n - 1) / 2)` are kept verbatim as natural
number division; for odd `n` they agree with the source's rational exponents since
`2 ∣ n - 1` and `8 ∣ n ^ 2 - 1`. Multiplicativity in the second argument is written in the
source's order `J(a | m * n) = J(a | m) * J(a | n)`.

Each clause is a thin atomic bridge to the corresponding canonical mathlib fact.

For the source's hypothesis "`m`, `n` are odd positive integers" positivity is retained explicitly
as `0 < n` (resp. `0 < m`) together with oddness; `Odd` alone does not exclude `n = 0`.
-/

open NumberTheorySymbols

public section

/-
Theorem 12.2.1 (canonical owners): the mathlib facts underlying the six source
clauses are `jacobiSym.mul_left` (clause (1)), `jacobiSym.mul_right` (clause (2)),
`jacobiSym.mod_left'` together with `ZMod.intCast_eq_intCast_iff'` (clause (3)),
`jacobiSym.at_neg_one` with `ZMod.χ₄_eq_neg_one_pow` (clause (4)), `jacobiSym.at_two` with the
known law `χ₈ n = (-1) ^ ((n ^ 2 - 1) / 8)` for odd `n` (clause (5)), and
`jacobiSym.quadratic_reciprocity` (clause (6)).
-/

namespace jacobiSym

/-- Theorem 12.2.1 (1): the Jacobi symbol is multiplicative in its first argument: for an odd
positive modulus `n` and integers `a`, `b`, `J(a * b | n) = J(a | n) * J(b | n)`. -/
theorem mul_left_odd (a b : ℤ) (n : ℕ) (hnp : 0 < n) (hn : Odd n) :
    J(a * b | n) = J(a | n) * J(b | n) := jacobiSym.mul_left a b n

/-- Theorem 12.2.1 (2): the Jacobi symbol is multiplicative in its second argument: for odd
positive `m`, `n` and an integer `a`, `J(a | m * n) = J(a | m) * J(a | n)`. -/
theorem mul_right_odd (a : ℤ) (m n : ℕ) (hmp : 0 < m) (hm : Odd m)
    (hnp : 0 < n) (hn : Odd n) :
    J(a | m * n) = J(a | m) * J(a | n) := by
      exact jacobiSym.mul_right' a (Nat.ne_of_gt hmp) (Nat.ne_of_gt hnp)

/-- Theorem 12.2.1 (3): congruence invariance in the numerator: for integers `a`, `b` and an odd
modulus `n`, if `a ≡ b (mod n)` then `J(a | n) = J(b | n)`. -/
theorem eq_of_modEq {a b : ℤ} {n : ℕ} (hn : Odd n)
    (h : a ≡ b [ZMOD (n : ℤ)]) :
    J(a | n) = J(b | n) := by
      exact jacobiSym.mod_left' h

/-- Theorem 12.2.1 (4): for an odd positive `n`, `J(-1 | n) = (-1) ^ ((n - 1) / 2)`. -/
theorem at_neg_one_eq_neg_one_pow (n : ℕ) (hnp : 0 < n) (hn : Odd n) :
    J(-1 | n) = (-1 : ℤ) ^ ((n - 1) / 2) := by
      have h : n / 2 = (n - 1) / 2 := by
        have hn2 := Nat.odd_iff.mp hn
        omega
      simpa only [h] using (jacobiSym.at_neg_one hn).trans (ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn))

/-- Theorem 12.2.1 (5): for an odd positive `n`, `J(2 | n) = (-1) ^ ((n ^ 2 - 1) / 8)`. -/
theorem at_two_eq_neg_one_pow_div_eight (n : ℕ) (hnp : 0 < n) (hn : Odd n) :
    J(2 | n) = (-1 : ℤ) ^ ((n ^ 2 - 1) / 8) := by
      have ho := Nat.odd_iff.mp hn
      have hh : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hnp
      have hs : n ^ 2 % 16 = (n % 16) ^ 2 % 16 := Nat.pow_mod _ _ _
      have h8 : n % 8 = (n % 16) % 8 := by omega
      rw [jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight, ho, h8, neg_one_pow_eq_pow_mod_two]
      have hr : n % 16 < 16 := Nat.mod_lt _ (by decide)
      interval_cases he : n % 16 <;> norm_num at *
      all_goals
        first
        | omega
        | simp only [show ((n ^ 2 - 1) / 8) % 2 = 0 by omega, pow_zero]
        | simp only [show ((n ^ 2 - 1) / 8) % 2 = 1 by omega, pow_one]

/-- Theorem 12.2.1 (6): quadratic reciprocity for the Jacobi symbol in signed form: for odd
positive `m`, `n`, `J(m | n) = (-1) ^ ((m - 1) / 2 * ((n - 1) / 2)) * J(n | m)`. -/
theorem quadratic_reciprocity_signed (m n : ℕ) (hmp : 0 < m) (hm : Odd m)
    (hnp : 0 < n) (hn : Odd n) :
    J((m : ℤ) | n) = (-1 : ℤ) ^ ((m - 1) / 2 * ((n - 1) / 2)) * J((n : ℤ) | m) := by
      have h₁ : m / 2 = (m - 1) / 2 := by
        have h := Nat.odd_iff.mp hm
        omega
      have h₂ : n / 2 = (n - 1) / 2 := by
        have h := Nat.odd_iff.mp hn
        omega
      simpa only [h₁, h₂] using jacobiSym.quadratic_reciprocity hm hn

end jacobiSym
