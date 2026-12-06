/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Div

/-!
# Decimal digit sums and congruence modulo 9

For a list `L = [a_0, a_1, …, a_{k-1}]` of decimal digits, the numeral
`Nat.ofDigits 10 L = a_{k-1}⋯a_1a_0` and its digit sum `L.sum = a_0 + a_1 + ⋯ + a_{k-1}`
are congruent modulo `9`, because `10 ≡ 1 [MOD 9]`. Consequently `Nat.ofDigits 10 L` is
divisible by `9` (respectively by `3`) exactly when `L.sum` is.
-/

public section

namespace Nat

/-- For any list `L` of decimal digits, the numeral `Nat.ofDigits 10 L` is congruent modulo `9` to
the digit sum `L.sum`, since each power of `10` is congruent to `1` modulo `9`. -/
theorem ofDigits_ten_modEq_sum (L : List ℕ) : ofDigits 10 L ≡ L.sum [MOD 9] := sorry

/-- A numeral `Nat.ofDigits 10 L` given by a list of decimal digits is divisible by `9` if and only
if the digit sum `L.sum` is divisible by `9`. -/
theorem nine_dvd_ofDigits_iff (L : List ℕ) : 9 ∣ ofDigits 10 L ↔ 9 ∣ L.sum := sorry

/-- A numeral `Nat.ofDigits 10 L` given by a list of decimal digits is divisible by `3` if and only
if the digit sum `L.sum` is divisible by `3`. -/
theorem three_dvd_ofDigits_iff (L : List ℕ) : 3 ∣ ofDigits 10 L ↔ 3 ∣ L.sum := sorry

end Nat
