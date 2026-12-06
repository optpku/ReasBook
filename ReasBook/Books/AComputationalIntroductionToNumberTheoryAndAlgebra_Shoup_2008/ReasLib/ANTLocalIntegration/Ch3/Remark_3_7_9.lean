/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation
public import Mathlib.Data.Nat.Size

/-!
# Remark 3.7.9: the sign-and-digit representation and the length `len`

The source's §3.3.5 "Summary" preamble fixes the standing representation of large integers and the
length function that Theorem 3.3 and the rest of §3.3–§3.5 use. Assuming that "arbitrarily large
integers are represented as described at the beginning of this section, with a sign bit and a vector
of base-`B` digits, where `B` is a constant power of 2", the source may state Theorem 3.3: addition
and subtraction in time `O (len (a) + len (b))`, multiplication in time
`O (len (a) · len (b))`, and, for `b ≠ 0`, quotient and remainder in time
`O (len (b) · len (q))`.

The same preamble defines the length: for an integer `a`, its *bit length* `len (a)` is "the number
of bits in the binary representation of `|a|`", namely `⌊log₂ |a|⌋ + 1` when `a ≠ 0` and `1` when
`a = 0`; and "if `a` is a positive, `ℓ`-bit integer, then `log₂ a < ℓ ≤ log₂ a + 1`, or
equivalently `2 ^ (ℓ - 1) ≤ a < 2 ^ ℓ`".

The concrete sign-and-digit data and the length owner live in
`Ch3.Remark_3_7_9_Representation` (`Int.bitLength`, `Int.signDigit`, `Int.baseBDigits`,
`Int.baseBDigit`, `Int.baseBDigitCount`, the structure `Int.BaseBRepresentation`, and its canonical
inhabitant `Int.baseBRepresentation`). This target file records the labeled source-facing entries:
the representation existence clause, the defining value of `len` at zero and off zero, the
bit-length inequalities, and the reconstruction of `a` from its sign bit and digit vector.
-/

public section

namespace Int

/-- Remark 3.7.9 (1) (representation): every integer `a` is represented, in the section's base `B`
with `1 < B`, by a sign bit together with a vector of base-`B` digits — the data structure
`BaseBRepresentation B a` — whose signed base-`B` evaluation recovers `a`, i.e.
`a = ±(a (k - 1) ⋯ a 0)_B`. The representation is exhibited by the canonical inhabitant
`baseBRepresentation B hB a`. -/
theorem exists_baseBRepresentation {B : ℕ} (hB : 1 < B) (a : ℤ) :
    ∃ R : BaseBRepresentation B a, R.sign = a.sign ∧ R.digits = baseBDigits B a ∧
      R.sign * (Nat.ofDigits B R.digits : ℤ) = a :=
  sorry

/-- Remark 3.7.9 (2) (`len` at zero): the source's `len (a)` is `1` at `a = 0`, matching the
source's case distinction "`len (a) := ⌊log₂ |a|⌋ + 1` if `a ≠ 0`, and `1` if `a = 0`". This is
where the source's `len` differs from mathlib's `Nat.size`, which is `0` at `0`. -/
theorem bitLength_zero : bitLength 0 = 1 :=
  sorry

/-- Remark 3.7.9 (3) (`len` off zero): for `a ≠ 0` the source's `len (a)` is the number of bits of
`|a|`, i.e. `⌊log₂ |a|⌋ + 1 = Nat.size a.natAbs`. -/
theorem bitLength_eq_size_of_ne_zero {a : ℤ} (ha : a ≠ 0) : bitLength a = a.natAbs.size :=
  sorry

/-- Remark 3.7.9 (4) (bit-length inequalities): if `a` is a positive `ℓ`-bit integer with
`ℓ = len (a)`, then `log₂ a < ℓ ≤ log₂ a + 1`, "or equivalently `2 ^ (ℓ - 1) ≤ a < 2 ^ ℓ`". The
right-hand inequality `a < 2 ^ len (a)` is recorded here at `a = a.natAbs`; the left-hand inequality
`2 ^ (len (a) - 1) ≤ a.natAbs` is the companion clause `(5)`. -/
theorem natAbs_lt_two_pow_bitLength (a : ℤ) : a.natAbs < 2 ^ bitLength a :=
  sorry

/-- Remark 3.7.9 (5) (bit-length inequalities, lower bound): the source's `2 ^ (ℓ - 1) ≤ a` for a
positive `ℓ`-bit integer `a`, i.e. `2 ^ (len (a) - 1) ≤ a.natAbs`. Together with clause `(4)` this
is the "equivalently" form of `log₂ a < ℓ ≤ log₂ a + 1`. -/
theorem two_pow_bitLength_sub_one_le_natAbs (a : ℤ) (ha : a ≠ 0) :
    2 ^ (bitLength a - 1) ≤ a.natAbs := by
  rw [bitLength_eq_size_of_ne_zero ha]
  exact Nat.lt_size.mp (by
    have hpos := Nat.size_pos.mpr (Int.natAbs_pos.mpr ha)
    omega)

/-- Remark 3.7.9 (6) (reconstruction): an integer `a` is recovered from its sign bit and its
base-`B` digit vector, `a = ±(a (k - 1) ⋯ a 0)_B`, at the canonical representation. This is the
source's defining equation `a = ±∑ i < k, aᵢ · B ^ i` for the data structure of §3.3. -/
theorem baseBRepresentation_reconstructs {B : ℕ} (hB : 1 < B) (a : ℤ) :
    (baseBRepresentation B hB a).sign * (Nat.ofDigits B (baseBRepresentation B hB a).digits : ℤ) = a :=
  sorry

end Int

-- Remark 3.7.9: canonical anchors for the length function `len`, the sign and digit vector of the
-- source's representation, and its reconstruction equation.
#check Int.bitLength
#check Int.signDigit
#check Int.baseBDigits
#check Int.baseBDigit
#check Int.baseBDigitCount
#check Int.BaseBRepresentation
#check Int.baseBRepresentation
#check Int.baseBRepresentation_digits
#check Int.baseBRepresentation_sign
#check Int.baseBRepresentation_value_eq
#check Nat.size
#check Nat.size_pos
#check Nat.size_le
#check Nat.lt_size_self
#check Nat.ofDigits
#check Nat.ofDigits_digits

end
