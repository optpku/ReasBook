/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Bitwise
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The sign-and-digit representation of large integers and the length function `len`

This module is the reusable foundation for `Ch3/Remark_3_7_9.lean` (source Remark 3.7.9, the
preamble of §3.3.5 "Summary"). The source fixes the representation of an integer `a` used
throughout §3.3: writing `a = ±∑ i < k, aᵢ · B ^ i = ±(a (k - 1) ⋯ a 1 a 0)_B` with
`0 ≤ aᵢ < B`, "`a` will be represented in memory as a data structure consisting of the vector of
base-`B` digits `a 0, …, a (k - 1)`, along with a 'sign bit' to indicate the sign of `a`", where the
base `B` is a constant power of two (Remark 3.4.1), and where "to ensure a unique representation, if
`a` is non-zero, then the high-order digit `a (k - 1)` in this representation should be non-zero".

The same preamble defines the source's length function: for an integer `a`, "its bit length, or
simply, its length, which we denote by `len (a)`", is "the number of bits in the binary
representation of `|a|`", namely `⌊log₂ |a|⌋ + 1` when `a ≠ 0` and `1` when `a = 0`. Notice that
this is *not* quite mathlib's `Nat.size`: they differ exactly at zero, where the source has
`len 0 = 1` while `Nat.size 0 = 0`. The source-faithful total owner is therefore
`Int.bitLength a := max 1 a.natAbs.size`, which agrees with `Nat.size a.natAbs` for `a ≠ 0`.

The reusable non-`Prop` data owners are:

- `Int.bitLength`, the source's `len`;
- `Int.signDigit`, the source's sign bit `sign a` (`-1`, `0`, or `1`);
- `Int.baseBDigits`, the source's base-`B` digit vector `(a (k - 1), …, a 0)` in little-endian
  order, namely mathlib's `Nat.digits B a.natAbs`, together with the point reads `Int.baseBDigit`
  and the digit count `Int.baseBDigitCount`;
- `Int.BaseBRepresentation`, the source's data structure bundling a sign bit with a base-`B` digit
  vector and its reconstruction equation; and
- `Int.baseBRepresentation`, the canonical inhabitant of that structure for a given `a`.

The reconstruction equation and the digit-side conditions are `Prop`-valued; the sign, the digit
vector, and the length are deterministic functions of `a` and `B` and depend on no proof
obligation.
-/

public section

namespace Int

/-- The source's length function `len`: the number of bits in the binary representation of `|a|`,
i.e. `⌊log₂ |a|⌋ + 1` when `a ≠ 0` and `1` when `a = 0`. It is `max 1 a.natAbs.size`, which
coincides with mathlib's bit length `Nat.size a.natAbs` off zero and records the source's `len 0 = 1`
convention at zero. -/
def bitLength (a : ℤ) : ℕ :=
  max 1 a.natAbs.size

/-- The source's sign bit of `a`: the sign of `a` as `-1`, `0`, or `1`, i.e. mathlib's `Int.sign`.
This is the "bit indicating the sign" of the source's data structure. -/
def signDigit (a : ℤ) : ℤ :=
  a.sign

/-- The source's base-`B` digit vector of `a`, in the little-endian order `a 0, a 1, …, a (k - 1)`
in which the digits are stored: the base-`B` digits of the magnitude `|a|`, i.e. mathlib's
`Nat.digits B a.natAbs`. -/
def baseBDigits (B : ℕ) (a : ℤ) : List ℕ :=
  Nat.digits B a.natAbs

/-- The source's digit `a i` of `a` at position `i`, read off the digit vector `baseBDigits B a`; the
fallback value `0` beyond the end of the vector is a total-function device, the representation only
reads positions `i < baseBDigitCount B a`. -/
def baseBDigit (B : ℕ) (a : ℤ) (i : ℕ) : ℕ :=
  (baseBDigits B a).getD i 0

/-- The number of base-`B` digits in the source's digit vector, i.e. the `k` of the expansion
`a = ±(a (k - 1) ⋯ a 0)_B`. -/
def baseBDigitCount (B : ℕ) (a : ℤ) : ℕ :=
  (baseBDigits B a).length

/-- The source's data structure for an integer `a` in base `B`: a sign bit `sign` together with a
vector `digits` of base-`B` digits whose signed evaluation recovers `a`, i.e.
`sign * (Nat.ofDigits B digits) = a`. The digit-side conditions record the source's requirements that
every digit satisfy `0 ≤ aᵢ < B` and that the high-order digit of the unique representation of a
non-zero `a` be non-zero. All fields except the digit vector and the sign are `Prop`-valued
constraints. -/
structure BaseBRepresentation (B : ℕ) (a : ℤ) where
  /-- The sign bit of the representation, equal to the sign of `a`. -/
  sign : ℤ
  /-- The vector of base-`B` digits `a 0, …, a (k - 1)` in little-endian order. -/
  digits : List ℕ
  /-- Each digit of the vector is a valid base-`B` digit, `0 ≤ aᵢ < B`. -/
  digits_lt_base : ∀ d ∈ digits, d < B
  /-- The source's uniqueness convention: for a non-zero `a` the high-order digit of the
  representation is non-zero. -/
  high_digit_ne_zero : a ≠ 0 → ∀ h : digits ≠ [], digits.getLast h ≠ 0
  /-- The sign bit is the sign of `a`, `-1`, `0`, or `1`. -/
  sign_eq : sign = a.sign
  /-- The reconstruction equation: the signed base-`B` evaluation of the digit vector recovers
  `a`, i.e. `a = ±(a (k - 1) ⋯ a 0)_B`. -/
  value_eq : sign * (Nat.ofDigits B digits : ℤ) = a

/-- The source's digit vector is a valid vector of base-`B` digits, `a i < B` for every position
`i` of the vector. This is the `digits_lt_base` condition discharged at the canonical digit vector
`baseBDigits B a`. -/
theorem baseBDigits_lt_base {B : ℕ} (hB : 1 < B) (a : ℤ) : ∀ d ∈ baseBDigits B a, d < B :=
  sorry

/-- The source's uniqueness convention at the canonical digit vector: for `a ≠ 0` the high-order
digit of `baseBDigits B a` is non-zero, so the representation of a non-zero `a` is unique. -/
theorem baseBDigits_getLast_ne_zero {B : ℕ} (hB : 1 < B) (a : ℤ) (ha : a ≠ 0)
    (h : baseBDigits B a ≠ []) : (baseBDigits B a).getLast h ≠ 0 :=
  sorry

/-- The canonical inhabitant of the source's data structure at the section's base `B` with
`1 < B`: the sign bit `sign a` together with the base-`B` digit vector `Nat.digits B a.natAbs` of
`a`, reconstructing `a` as `±(a (k - 1) ⋯ a 0)_B`. This is concrete data — the sign and the digit
vector are `Int.sign` and `Nat.digits` of `|a|` — and only the side conditions and the reconstruction
equation remain proof obligations. The base hypothesis `1 < B` is the source's standing
`B ≥ 2` convention (the base is a power of two, Remark 3.4.1). -/
def baseBRepresentation (B : ℕ) (hB : 1 < B) (a : ℤ) : BaseBRepresentation B a where
  sign := a.sign
  digits := baseBDigits B a
  digits_lt_base := baseBDigits_lt_base hB a
  high_digit_ne_zero := baseBDigits_getLast_ne_zero hB a
  sign_eq := rfl
  value_eq := by sorry

/-- The canonical representation's digit vector is the source's base-`B` digit vector of `a`. This
is the defining equation of `baseBRepresentation`, exposing the concrete data field. -/
theorem baseBRepresentation_digits {B : ℕ} (hB : 1 < B) (a : ℤ) :
    (baseBRepresentation B hB a).digits = baseBDigits B a :=
  sorry

/-- The canonical representation's sign bit is the sign of `a`. This is the defining equation of
`baseBRepresentation`, exposing the concrete sign field. -/
theorem baseBRepresentation_sign {B : ℕ} (hB : 1 < B) (a : ℤ) :
    (baseBRepresentation B hB a).sign = a.sign :=
  sorry

/-- Reconstruction for the canonical representation: `a` is recovered from its sign bit and its
base-`B` digit vector, `a = ±(a (k - 1) ⋯ a 0)_B`. This is the source's reconstruction equation
`a = ±∑ i < k, aᵢ · B ^ i` at the canonical representation. -/
theorem baseBRepresentation_value_eq {B : ℕ} (hB : 1 < B) (a : ℤ) :
    (baseBRepresentation B hB a).sign * (Nat.ofDigits B (baseBRepresentation B hB a).digits : ℤ) = a :=
  sorry

end Int

end
