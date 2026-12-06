/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Definition 21.4.1 (book: Appendix A2): binomial coefficients

Source (Shoup, Appendix A2, keyed as Definition 21.4.1): for integers `n` and `k` with
`0 ≤ k ≤ n`, the binomial coefficient is defined by the factorial ratio

  `n.choose k = n! / (k! * (n - k)!)`,

and equivalently by the falling-factorial ratio

  `n.choose k = n (n - 1) ⋯ (n - k + 1) / k!`,

where `n (n - 1) ⋯ (n - k + 1)` is `Nat.descFactorial n k`.

Mathlib already owns this notion as the Pascal-recursion binomial coefficient
`Nat.choose : ℕ → ℕ → ℕ` (notation `n.choose k`), so no new carrier or alias is introduced. Both of
the source's displayed formulas are exact canonical theorems: the factorial ratio is
`Nat.choose_eq_factorial_div_factorial` (under the source's hypothesis `k ≤ n`), and the
falling-factorial ratio is `Nat.choose_eq_descFactorial_div_factorial`. The falling factorial
`n (n - 1) ⋯ (n - k + 1)` itself is `Nat.descFactorial`, related to `Nat.choose` by
`Nat.descFactorial_eq_factorial_mul_choose`.

This is a pure canonical-reuse item: the labeled entry is the `#check` block below, and no
redundant public alias is introduced.
-/

@[expose] public section

/-
Definition 21.4.1: for natural numbers `n` and `k`, the binomial coefficient
`Nat.choose n k` is the factorial ratio `n ! / (k ! * (n - k) !)` when `k ≤ n`, and it is also
the falling-factorial ratio `n.descFactorial k / k !`, where
`n.descFactorial k = n (n - 1) ⋯ (n - k + 1)`.
-/
#check (Nat.choose : ℕ → ℕ → ℕ)

#check (Nat.choose_eq_factorial_div_factorial :
  ∀ {n k : ℕ}, k ≤ n → n.choose k = n.factorial / (k.factorial * (n - k).factorial))

#check (Nat.choose_eq_descFactorial_div_factorial :
  ∀ (n k : ℕ), n.choose k = n.descFactorial k / k.factorial)

#check (Nat.descFactorial : ℕ → ℕ → ℕ)

#check (Nat.descFactorial_eq_factorial_mul_choose :
  ∀ (n k : ℕ), n.descFactorial k = k.factorial * n.choose k)
