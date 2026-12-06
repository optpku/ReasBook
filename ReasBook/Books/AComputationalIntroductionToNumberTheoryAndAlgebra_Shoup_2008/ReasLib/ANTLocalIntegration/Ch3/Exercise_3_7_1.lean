/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Size

/-!
# Exercise 3.7.1: division with remainder `a = b * q + r`, `0 ≤ r < b`

The source (§3.3.4, division with remainder) fixes a base `B` and reads two unsigned integers from
their base-`B` digit vectors, `a = (a_{k-1}⋯a_0)_B` and `b = (b_{ℓ-1}⋯b_0)_B`, with `k ≥ 1`,
`ℓ ≥ 1` and high-order digit `b_{ℓ-1} ≠ 0`. It asks for `q` and `r` with `a = b * q + r` and
`0 ≤ r < b`. When `k < ℓ` the source notes `a < b`, so `q = 0` and `r = a` works, and it
bounds the quotient by `m := k - ℓ + 1` base-`B` digits, `q = (q_{m-1}⋯q_0)_B`.

Mathlib already owns the concrete machinery this goal is phrased in: the little-endian base-`B`
digit vector `Nat.digits B n` and the value `Nat.ofDigits B L` it recovers (round-tripping through
`Nat.ofDigits_digits`), the digit-count/power equivalences `Nat.digits_length_le_iff` and
`Nat.lt_digits_length_iff`, and, on the arithmetic side, the canonical division-with-remainder API
`Nat.div_add_mod` / `Nat.mod_lt`. The statements below are therefore thin source-facing bridges that
read the source's clauses off that canonical API, with the digit lengths `k`, `ℓ` the canonical
`(Nat.digits B _).length` and the source's `m` named as `Nat.quotientDigitBound`.
-/

public section

namespace Nat

/-- Helper (not a labeled clause): the source's quantity `m := k - ℓ + 1`, the bound on the number
of base-`B` digits of the quotient `q`. The digit counts `k = (Nat.digits B a).length` and
`ℓ = (Nat.digits B b).length` are the lengths of the canonical base-`B` digit vectors of `a` and
`b`. -/
def quotientDigitBound (B a b : ℕ) : ℕ :=
  (Nat.digits B a).length - (Nat.digits B b).length + 1

/-- Helper (not a labeled clause): unfolding companion for `Nat.quotientDigitBound`, exposing
`m := k - ℓ + 1` on the canonical base-`B` digit lengths. -/
theorem quotientDigitBound_def (B a b : ℕ) :
    quotientDigitBound B a b = (Nat.digits B a).length - (Nat.digits B b).length + 1 :=
  sorry

/-- Exercise 3.7.1 (1): for unsigned integers `a = (a_{k-1}⋯a_0)_B` and
`b = (b_{ℓ-1}⋯b_0)_B` with `b ≠ 0`, there exist `q` and `r` with `a = b * q + r`
and `0 ≤ r < b`. This is the source's goal ("we want to compute `q` and `r` such that
`a = b q + r` and `0 ≤ r < b`"), realized by the canonical witnesses `q = a / b`,
`r = a % b` via `Nat.div_add_mod` and `Nat.mod_lt`. The base-`B` reading
`a = Nat.ofDigits B (Nat.digits B a)` is recovered by `Nat.ofDigits_digits`, and the hypothesis
`b ≠ 0` is the source's `ℓ ≥ 1` together with digit `b_{ℓ-1} ≠ 0`. -/
theorem divRem_spec (B : ℕ) (hB : 1 < B) (a b : ℕ) (hb : b ≠ 0) :
    ∃ q r : ℕ, a = b * q + r ∧ r < b :=
  sorry

/-- Exercise 3.7.1 (2): in the `k < ℓ` case the source asserts `a < b`, which justifies the
shortcut `q ← 0`, `r ← a`. Here `k = (Nat.digits B a).length` and
`ℓ = (Nat.digits B b).length`, so the digit-length comparison gives `a < b`. -/
theorem lt_of_digits_length_lt (B : ℕ) (hB : 1 < B) (a b : ℕ) (hb : b ≠ 0)
    (h : (Nat.digits B a).length < (Nat.digits B b).length) :
    a < b :=
  sorry

/-- Exercise 3.7.1 (3): the source's bound that the quotient `q` has at most `m := k - ℓ + 1`
base-`B` digits, `q = (q_{m-1}⋯q_0)_B`. With `q = a / b` this reads
`(Nat.digits B (a / b)).length ≤ Nat.quotientDigitBound B a b`; the bound is driven by the
digit-count/power equivalences `Nat.digits_length_le_iff` / `Nat.lt_digits_length_iff`. -/
theorem digits_div_length_le (B : ℕ) (hB : 1 < B) (a b : ℕ) (hb : b ≠ 0) :
    (Nat.digits B (a / b)).length ≤ quotientDigitBound B a b :=
  sorry

-- Canonical Lean anchors for the item: the base-`B` digit vector `Nat.digits` and its value
-- `Nat.ofDigits`, the round-trip and digit-count/power lemmas, the base-`B` high-order digit, and
-- the division-with-remainder API.
/-- The original quotient length bound allows leading zero digits in the dividend. -/
theorem paddedQuotientLength (B : ℕ) (hB : 1 < B) (as bs : List ℕ)
    (ha : 0 < as.length) (hb : 0 < bs.length) (htop : bs.getLastD 0 ≠ 0)
    (has : ∀ digit ∈ as, digit < B) (hbs : ∀ digit ∈ bs, digit < B) :
    (as.length < bs.length → Nat.ofDigits B as < Nat.ofDigits B bs) ∧
    (bs.length ≤ as.length →
      (Nat.digits B (Nat.ofDigits B as / Nat.ofDigits B bs)).length ≤
        as.length - bs.length + 1) :=
  sorry

#check Nat.digits
#check Nat.ofDigits
#check Nat.ofDigits_digits
#check Nat.digits_ne_nil_iff_ne_zero
#check Nat.digits_length_le_iff
#check Nat.lt_digits_length_iff
#check Nat.length_digits
#check Nat.getLast_digit_ne_zero
#check Nat.div_add_mod
#check Nat.mod_lt

end Nat

end
