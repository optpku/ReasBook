/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Definition_8_50_Multiplicative
public import NumberFields_Keune_2023.Ch8.Proposition_8_51_EulerProduct
public import Mathlib.NumberTheory.LSeries.Basic

/-! # Theorem 8.16 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped LSeries.notation

namespace ArithmeticFunction

theorem IsMultiplicativeOfCoprime.isMultiplicative_of_one_ne_zero {a : ArithmeticFunction ℂ}
    (h_mult : IsMultiplicativeOfCoprime a) (h_one : a 1 ≠ 0) : a.IsMultiplicative :=
  by
    constructor
    · have hone := h_mult (m := 1) (n := 1) (by decide) (by decide) (by decide)
      simpa [h_one] using (mul_right_inj' h_one).mp (show a 1 * a 1 = a 1 * 1 by simpa using hone.symm)
    · intro m n hmn
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      exact h_mult (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hmn

theorem IsMultiplicativeOfCoprime.isMultiplicative_or_eq_zero_of_summable_norm
    {a : ArithmeticFunction ℂ} (s : ℂ) (h_mult : IsMultiplicativeOfCoprime a)
    (h_abs : Summable (fun n ↦ ‖LSeries.term (a : ℕ → ℂ) s n‖)) :
    a.IsMultiplicative ∨ ∀ n : ℕ, 0 < n → a n = 0 :=
  by
    by_cases h : a 1 = 0
    · right
      intro n hn
      simpa [h] using h_mult (m := 1) (n := n) (by decide) hn (Nat.coprime_one_left n)
    · exact Or.inl (h_mult.isMultiplicative_of_one_ne_zero h)

theorem IsMultiplicativeOfCoprime.eulerProduct_hasProd_LSeries (a : ArithmeticFunction ℂ) (s : ℂ)
    (h_mult : IsMultiplicativeOfCoprime a)
    (h_abs : Summable (fun n ↦ ‖LSeries.term (a : ℕ → ℂ) s n‖)) :
    HasProd (fun p : Nat.Primes ↦ ∑' k : ℕ, LSeries.term (a : ℕ → ℂ) s ((p : ℕ) ^ k))
      (LSeries (a : ℕ → ℂ) s) :=
  by
    rcases h_mult.isMultiplicative_or_eq_zero_of_summable_norm s h_abs with h | h
    · exact h.eulerProduct_hasProd_LSeries s h_abs
    · have hz (n : ℕ) : LSeries.term (a : ℕ → ℂ) s n = 0 := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hn, h n (Nat.pos_of_ne_zero hn), zero_div]
      simpa only [LSeries,hz,tsum_zero] using (hasProd_zero_zero (β := Nat.Primes) (α := ℂ))

end ArithmeticFunction
