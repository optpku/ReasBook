/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size

/-!
# Generalized digit counts and quadratic digit costs

For an `ℓ`-bit natural number and a base `B = 2 ^ w`, the number of base-`B` digits is the ceiling
`⌈len ℓ / len B⌉`, written `(Nat.size ℓ + (w - 1)) / w`. The quadratic per-digit cost of the
schoolbook multiplication and division algorithms is `n ^ 2` in that digit count. Doubling the bit
length of the base at most halves the digit count, so the quadratic cost does not increase, while a
base of about half the word bit length has at least as many digits as one of the full word bit
length. These facts are recorded below together with the total digit-count and cost functions.
-/

public section

namespace GeneralizedDigitCount

/-- The number of base-`B` digits of an `ℓ`-bit natural number when the base is `B = 2 ^ w`, namely
the ceiling `(Nat.size ℓ + (w - 1)) / w` of the ratio of the two bit lengths. It is `0` when
`w = 0`. -/
def baseDigitCount (ℓ w : ℕ) : ℕ :=
  (Nat.size ℓ + (w - 1)) / w

/-- The base-`B` digit count of an `ℓ`-bit number at base bit length `w` unfolds to the explicit
ceiling division `(Nat.size ℓ + (w - 1)) / w`. -/
theorem baseDigitCount_def (ℓ w : ℕ) :
    baseDigitCount ℓ w = (Nat.size ℓ + (w - 1)) / w :=
  sorry

/-- The base-`B` digit count of an `ℓ`-bit number never exceeds `ℓ` when the base bit length is
positive and at most the bit length of the number. -/
theorem baseDigitCount_le (ℓ w : ℕ) (hw : 0 < w) (h : w ≤ Nat.size ℓ) :
    baseDigitCount ℓ w ≤ Nat.size ℓ :=
  sorry

/-- The base-`B` digit count is antitone in the base bit length: a larger base has at most as many
digits. -/
theorem baseDigitCount_le_of_le (ℓ w w' : ℕ) (hw : 0 < w) (hw' : 0 < w') (hww : w ≤ w') :
    baseDigitCount ℓ w' ≤ baseDigitCount ℓ w :=
  sorry

/-- Doubling the bit length of the base at most halves the base-`B` digit count, and the halved
count is at most twice the doubled-base count. -/
theorem baseDigitCount_eq_of_double (ℓ w : ℕ) (hw : 0 < w) :
    baseDigitCount ℓ (2 * w) ≤ baseDigitCount ℓ w ∧
      baseDigitCount ℓ w ≤ 2 * baseDigitCount ℓ (2 * w) :=
  sorry

/-- The quadratic cost in the number of base-`B` digits: `baseDigitCost n = n ^ 2`. -/
def baseDigitCost (n : ℕ) : ℕ :=
  n ^ 2

/-- The quadratic digit cost of `n` base-`B` digits unfolds to `n ^ 2`. -/
theorem baseDigitCost_def (n : ℕ) : baseDigitCost n = n ^ 2 :=
  sorry

/-- The discrete factor of four: squaring a digit count and quadrupling the square of the halved
count never decreases the latter, since `(n + 1) / 2` is at least `n / 2`. -/
theorem baseDigitCount_double_quarters_cost (n : ℕ) : n ^ 2 ≤ 4 * ((n + 1) / 2) ^ 2 :=
  sorry

/-- Doubling the bit length of the base does not increase the quadratic cost in the base-`B` digit
count of an `ℓ`-bit number. -/
theorem baseDigitCost_double_le (ℓ w : ℕ) (hw : 0 < w) :
    baseDigitCost (baseDigitCount ℓ (2 * w)) ≤ baseDigitCost (baseDigitCount ℓ w) :=
  sorry

/-- A base whose bit length equals the bit length of the number has at most `ℓ` base-`B` digits. -/
theorem baseDigitCount_le_size (ℓ : ℕ) (h : 0 < Nat.size ℓ) :
    baseDigitCount ℓ (Nat.size ℓ) ≤ Nat.size ℓ :=
  sorry

/-- A base of half the word bit length has at least as many base-`B` digits as a base of the full
word bit length, for word bit lengths of at least two. -/
theorem baseDigitCount_half_le (ℓ w : ℕ) (hw : 0 < w) (h2 : 2 ≤ w) :
    baseDigitCount ℓ w ≤ baseDigitCount ℓ (w / 2) :=
  sorry

end GeneralizedDigitCount

end
