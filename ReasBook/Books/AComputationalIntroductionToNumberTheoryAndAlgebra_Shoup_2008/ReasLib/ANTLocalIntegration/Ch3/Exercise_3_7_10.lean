/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_10_ShiftCost
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Exercise 3.7.10: shifting an unsigned integer left by `s` bits

The source (Exercise 3.20) asks for an algorithm that shifts a given unsigned integer `a` to the
left by a specified number of bits `s`, that is, computes `b := a * 2 ^ s`, with running time
linear in the number of digits of the output.

For `ℕ`, the carrier of unsigned integers, the shift is the mathlib bit shift `a <<< s`, whose value
is `a * 2 ^ s` (`Nat.shiftLeft_eq_mul_pow`); the chapter's `len a`, the bit length, is `Nat.size a`,
so the output has `len a + s` digits for `a ≠ 0` (`Nat.size_shiftLeft`). The reusable data owners
`Nat.shiftLeftBits` (the output `b`) and `Nat.shiftLeftSteps` (the number of output digits written)
live in `Ch3.Exercise_3_7_10_ShiftCost`; this target file records the labeled source-facing entries:
the correctness of the shifted value and the linear running-time clause.
-/

public section

namespace Nat

/-- Copy the low-to-high binary digits after inserting the requested low zero bits. -/
def leftShiftDigitArray (a s : ℕ) : List ℕ :=
  if a = 0 then [0] else List.replicate s 0 ++ Nat.digits 2 a

theorem leftShiftDigitArray_spec (a s : ℕ) :
    Nat.ofDigits 2 (leftShiftDigitArray a s) = a * 2^s ∧
      (leftShiftDigitArray a s).length = max 1 (a * 2^s).size ∧
      (∀ digit ∈ leftShiftDigitArray a s, digit < 2) :=
  sorry

/-- The output-writing loop visits each emitted bit exactly once. -/
def leftShiftDigitArrayWrites (a s : ℕ) : ℕ :=
  (leftShiftDigitArray a s).foldl (fun count _ ↦ count + 1) 0

theorem leftShiftDigitArrayWrites_linear (a s : ℕ) :
    leftShiftDigitArrayWrites a s = (leftShiftDigitArray a s).length :=
  sorry

/-- Exercise 3.7.10 (1) (value): the algorithm's output is the shift of `a` by `s` bits, i.e.
`shiftLeftBits a s = a * 2 ^ s`, the source's `b := a * 2 ^ s`. This is the correctness clause,
bridging the named output datum to `Nat.shiftLeft_eq_mul_pow`. -/
theorem shiftLeftBits_eq_mul_pow (a s : ℕ) : shiftLeftBits a s = a * 2 ^ s :=
  sorry

/-- Exercise 3.7.10 (2) (cost): for a nonzero input `a ≠ 0`, the running time of the shift
algorithm is linear in the number of digits of the output,
`∃ C, 0 < C ∧ shiftLeftSteps a s ≤ C * (shiftLeftBits a s).size`. The side condition `a ≠ 0`
ensures the output digit count `(shiftLeftBits a s).size = size a + s` is positive, so the ratio is
well-posed; here `shiftLeftSteps a s = s + size a` is the number of output digits written and
`(shiftLeftBits a s).size` is the output's `len`, so the witness `C = 1` exhibits the linear
bound. -/
theorem shiftLeftSteps_linear (a s : ℕ) (ha : a ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ shiftLeftSteps a s ≤ C * (shiftLeftBits a s).size :=
  sorry

/-- Exercise 3.7.10 (3) (cost, exact form): for a nonzero input `a ≠ 0` the step count equals the
output digit count, `shiftLeftSteps a s = (shiftLeftBits a s).size`. This is the exact companion of
the linear clause: the write-out routine performs exactly one step per digit of the output, so the
witnessing constant `C = 1` is tight. -/
theorem shiftLeftSteps_eq_size {a : ℕ} (ha : a ≠ 0) (s : ℕ) :
    shiftLeftSteps a s = (shiftLeftBits a s).size :=
  sorry

#check Nat.shiftLeftSteps_eq_size

end Nat

-- Canonical mathlib anchors for this item: the bit shift and its value, the bit length `len` and
-- the size of a shift, and the base-`2 ^ w` digit-level meaning of a shift.
#check Nat.shiftLeft_eq_mul_pow
#check Nat.shiftLeft_eq
#check Nat.size_shiftLeft
#check Nat.size
#check Nat.size_pow
#check Nat.lt_size_self
#check Nat.size_le
#check Nat.digits_base_pow_mul
#check Nat.shiftLeftBits
#check Nat.shiftLeftSteps
#check Nat.shiftLeftBits_def
#check Nat.shiftLeftBits_size
#check Nat.shiftLeftBits_eq_mul_pow
#check Nat.shiftLeftSteps_linear

end
