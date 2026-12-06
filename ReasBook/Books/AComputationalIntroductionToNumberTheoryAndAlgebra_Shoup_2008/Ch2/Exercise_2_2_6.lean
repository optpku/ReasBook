/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Div
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Digits

/-!
# Exercise 2.2.6: decimal digit sums, congruence modulo 9, and the divisibility rules of thumb

Let `a` be a positive integer with base-10 representation `a = (a_{k-1}⋯a_1a_0)_10`, and let
`b := a_0 + a_1 + ⋯ + a_{k-1}` be the sum of its decimal digits. The source shows that
`a ≡ b [MOD 9]`, and deduces the usual rules of thumb: `a` is divisible by `9` (respectively by `3`)
if and only if its decimal digit sum is divisible by `9` (respectively by `3`).

The digits of `a` are read here as the list `L = [a_0, a_1, …, a_{k-1}]`, so that
`Nat.ofDigits 10 L = a` and the digit sum is `L.sum = b`; the numeral reading
`a = (a_{k-1}⋯a_1a_0)_10` is recovered by `Nat.ofDigits_digits`, i.e.
`Nat.ofDigits 10 (Nat.digits 10 a) = a`. The number-level counterparts of the three clauses are the
canonical mathlib theorems `Nat.modEq_nine_digits_sum`, `Nat.nine_dvd_iff` and `Nat.three_dvd_iff`;
the digit-list forms are owned by `ReasLib/NumberTheory/Digits.lean`.
-/

public section

/- Exercise 2.2.6: a positive integer is congruent modulo `9` to the sum of its decimal digits, and
is divisible by `9`, respectively by `3`, if and only if its decimal digit sum is divisible by `9`,
respectively by `3`. -/
#check (Nat.modEq_nine_digits_sum : ∀ n : ℕ, n ≡ (Nat.digits 10 n).sum [MOD 9])
#check (Nat.nine_dvd_iff : ∀ n : ℕ, 9 ∣ n ↔ 9 ∣ (Nat.digits 10 n).sum)
#check (Nat.three_dvd_iff : ∀ n : ℕ, 3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum)

/- Exercise 2.2.6 (1): the numeral with decimal digit list `L` is congruent modulo `9` to `L.sum`. -/
#check (Nat.ofDigits_ten_modEq_sum : ∀ L : List ℕ, Nat.ofDigits 10 L ≡ L.sum [MOD 9])

/- Exercise 2.2.6 (2): the numeral with decimal digit list `L` is divisible by `9` if and only if
`L.sum` is. -/
#check (Nat.nine_dvd_ofDigits_iff : ∀ L : List ℕ, 9 ∣ Nat.ofDigits 10 L ↔ 9 ∣ L.sum)

/- Exercise 2.2.6 (3): the numeral with decimal digit list `L` is divisible by `3` if and only if
`L.sum` is. -/
#check (Nat.three_dvd_ofDigits_iff : ∀ L : List ℕ, 3 ∣ Nat.ofDigits 10 L ↔ 3 ∣ L.sum)
