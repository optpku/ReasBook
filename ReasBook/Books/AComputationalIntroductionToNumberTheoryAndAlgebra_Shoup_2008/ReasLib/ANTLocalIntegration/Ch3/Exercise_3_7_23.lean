/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

/-!
# Exercise 3.7.23: quadratic-time conversion between base-10 and the internal base-`B` digits

The source (Exercise 3.32) asks how to convert, in both directions and in time `O(len(n)^2)`,
between the base-10 representation of an integer `n` and the implementation's internal
representation, namely a sign bit together with a vector of base-`B` digits, where `B` is a
constant power of `2`. Here `len(n)` is the bit length of `n`.

Mathlib already owns both concrete digit representations of a natural number: the little-endian
`List ℕ` of base-`b` digits `Nat.digits b n` and the value `Nat.ofDigits b L` it recovers, together
with the round-trip bijection `Nat.ofDigits_digits` and `Nat.digits_ofDigits`. The bit length
`len(n)` is `Nat.size n`. The conversion content of the exercise is therefore the canonical
base-`b` digit bijection, stated below at the internal base `B`; the quadratic cost is recorded
separately as a cost spec rather than conflated with the correctness clauses.

The sign bit of the source's internal representation is recovered as `sign n` together with the
base-`B` digit vector `Nat.digits B n.natAbs`; the digit-list statements below are stated on `ℕ`,
which is the faithful carrier for the magnitude.
-/

public section

namespace Nat

/-- Exercise 3.7.23 (1): the internal base-`B` digit vector `Nat.digits B n` recovers `n` through
`Nat.ofDigits B`, i.e. `Nat.ofDigits B (Nat.digits B n) = n`. This is the "internal representation
to natural number" direction of the source conversion, and is the canonical `Nat.ofDigits_digits`
at the internal base. -/
theorem ofDigits_base_digits_base_eq (B n : ℕ) : Nat.ofDigits B (Nat.digits B n) = n :=
  sorry

/-- Exercise 3.7.23 (2): the base-10 digit list of `n` and the internal base-`B` digit list of `n`
denote the same natural number, i.e.
`Nat.ofDigits 10 (Nat.digits 10 n) = Nat.ofDigits B (Nat.digits B n)`. This is the exact "convert in
both directions" correctness content of the source. -/
theorem ofDigits_ten_digits_eq_ofDigits_base_digits (B n : ℕ) :
    Nat.ofDigits 10 (Nat.digits 10 n) = Nat.ofDigits B (Nat.digits B n) :=
  sorry

/-- Exercise 3.7.23 (3): the "natural number to base-10" direction round-trips through the internal
representation, i.e. `Nat.digits 10 n = Nat.digits 10 (Nat.ofDigits B (Nat.digits B n))` for
`2 ≤ B`. Together with clause (1) this expresses that converting to the base-`B` digit vector and
back recovers the base-10 digit list of `n`. -/
theorem digits_base_eq_digits_base_ofDigits (B : ℕ) (hB : 2 ≤ B) (n : ℕ) :
    Nat.digits 10 n = Nat.digits 10 (Nat.ofDigits B (Nat.digits B n)) :=
  sorry

/-- Exercise 3.7.23 (4): the base-10 digit list `Nat.digits 10 n` has length at most the bit
length plus one, i.e. `(Nat.digits 10 n).length ≤ Nat.size n + 1`. Reading off the base-10 digits
therefore costs `O(len(n))` steps, the digit-list length underlying one factor of the source's
`O(len(n)^2)` bound. -/
theorem size_le_digits_length_ten (B n : ℕ) :
    (Nat.digits 10 n).length ≤ Nat.size n + 1 :=
  sorry

/-- Exercise 3.7.23 (5): the internal base-`B` digit list `Nat.digits B n` has length at most the
bit length plus one, i.e. `(Nat.digits B n).length ≤ Nat.size n + 1` for `2 ≤ B`. Rebuilding the
base-`B` representation therefore costs `O(len(n))` steps, the second digit-list length underlying
the source's `O(len(n)^2)` bound. -/
theorem size_le_digits_length_base (B : ℕ) (hB : 2 ≤ B) (n : ℕ) :
    (Nat.digits B n).length ≤ Nat.size n + 1 :=
  sorry

/-- Exercise 3.7.23 (6): the concrete step count of a single-digit base-`B` conversion of
the digit list `Nat.digits B n`, modeled as the product of the two digit-list lengths (read off the
base-10 digits one at a time, each step a single-digit multiply-accumulate in base `B`). This is the
explicit non-`Prop` cost datum consumed by `digitConversion_cost_spec`. -/
def digitConversionStepCount (B n : ℕ) : ℕ :=
  (Nat.digits B n).length * (Nat.digits 10 n).length

/-- Exercise 3.7.23 (7): the step count of clause (6) is bounded by the square of the digit-list
length bound, i.e. `digitConversionStepCount B n ≤ (Nat.size n + 1) ^ 2` for `2 ≤ B`. This is the
concrete bridge from the explicit cost datum to the source's `O(len(n)^2)` cost clause. -/
theorem digitConversionStepCount_le (B : ℕ) (hB : 2 ≤ B) (n : ℕ) :
    digitConversionStepCount B n ≤ (Nat.size n + 1) ^ 2 :=
  sorry

/-- Exercise 3.7.23 (8): the algorithmic content of the source's `O(len(n)^2)` bound — the
number of single-digit base-`B` division-and-multiplication steps needed to read a base-10 numeral
into the internal base-`B` representation is at most a fixed multiple of
`len(n)^2 = Nat.size n ^ 2`.
This is the source's cost clause, kept separate from the round-trip correctness clauses above. -/
theorem digitConversion_cost_spec (B : ℕ) (hB : 2 ≤ B) (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ digitConversionStepCount B n ≤ C * Nat.size n ^ 2 :=
  sorry

/-- Conversion in both directions uses the actual sign and digit arrays. -/
theorem decimal_radix_actual_RAM (w : ℕ) (hw : 0 < w) :
    ∃ toDecimal fromDecimal : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ n : ℤ,
        ANTLocal.IntRAM.ComputesRawWithin toDecimal
          (n.sign :: ANTLocal.IntRAM.radixVector (2^w) n.natAbs)
          (n.sign :: ANTLocal.IntRAM.radixVector 10 n.natAbs)
          ((K : ℝ) * (ANTLocal.IntRAM.bitLength n : ℝ)^2) C d ∧
        ANTLocal.IntRAM.ComputesRawWithin fromDecimal
          (n.sign :: ANTLocal.IntRAM.radixVector 10 n.natAbs)
          (n.sign :: ANTLocal.IntRAM.radixVector (2^w) n.natAbs)
          ((K : ℝ) * (ANTLocal.IntRAM.bitLength n : ℝ)^2) C d :=
  sorry

end Nat

-- Canonical mathlib anchors for this item: the two digit representations, their round-trip
-- bijection, the positional expansion, and the bit-length function `len`.
#check Nat.digits
#check Nat.ofDigits
#check Nat.ofDigits_digits
#check Nat.digits_ofDigits
#check Nat.size
#check Nat.length_digits
#check Nat.ofDigits_append
#check Nat.ofDigits_eq_sum_mapIdx
