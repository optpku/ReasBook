/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Exercise 3.4.1: the five basic unsigned arithmetic outputs (textbook p. 56)

This source item announces algorithms returning base-B representations of the sum,
difference, product, quotient, and remainder. It does not specify a running-time
bound or the later schoolbook implementations. Here the executable algorithms
use Lean's natural-number arithmetic and `Nat.digits` to produce canonical
little-endian outputs from the supplied input digit vectors. No claim about the
cost of these native arithmetic operations is made. The unsigned-difference projection is specified for a ≥ b; the additional signed
difference routine below supplies the required sign bit for arbitrary inputs. Division is specified for a nonzero divisor.
-/

public section

namespace Ch3

/-- The five unsigned result digit vectors announced in the source passage. -/
structure BasicUnsignedArithmeticOutputs where
  sumDigits : List ℕ
  differenceDigits : List ℕ
  productDigits : List ℕ
  quotientDigits : List ℕ
  remainderDigits : List ℕ

/-- Executable realization of the announcement. Inputs and outputs are stored
low digit first, so `Nat.ofDigits B` reads the source numeral correctly. -/
def exercise_3_4_1_outputs (B : ℕ) (as bs : List ℕ) : BasicUnsignedArithmeticOutputs :=
  let a := Nat.ofDigits B as
  let b := Nat.ofDigits B bs
  { sumDigits := Nat.digits B (a + b)
    differenceDigits := Nat.digits B (a - b)
    productDigits := Nat.digits B (a * b)
    quotientDigits := Nat.digits B (a / b)
    remainderDigits := Nat.digits B (a % b) }

/-- The returned sum represents a + b. -/
theorem exercise_3_4_1_add_digits (B : ℕ) (hB : 1 < B) (as bs : List ℕ) :
    Nat.ofDigits B (exercise_3_4_1_outputs B as bs).sumDigits =
      Nat.ofDigits B as + Nat.ofDigits B bs := by
  exact Nat.ofDigits_digits B _

/-- For nonnegative a - b, the unsigned difference represents that difference. -/
theorem exercise_3_4_1_sub_digits (B : ℕ) (hB : 1 < B) (as bs : List ℕ)
    (hle : Nat.ofDigits B bs ≤ Nat.ofDigits B as) :
    Nat.ofDigits B (exercise_3_4_1_outputs B as bs).differenceDigits =
      Nat.ofDigits B as - Nat.ofDigits B bs := by
  exact Nat.ofDigits_digits B _

/-- The returned product represents a · b. -/
theorem exercise_3_4_1_mul_digits (B : ℕ) (hB : 1 < B) (as bs : List ℕ) :
    Nat.ofDigits B (exercise_3_4_1_outputs B as bs).productDigits =
      Nat.ofDigits B as * Nat.ofDigits B bs := by
  exact Nat.ofDigits_digits B _

/-- With b nonzero, the quotient represents the floor of a / b. -/
theorem exercise_3_4_1_quotient_digits (B : ℕ) (hB : 1 < B) (as bs : List ℕ)
    (hb : Nat.ofDigits B bs ≠ 0) :
    Nat.ofDigits B (exercise_3_4_1_outputs B as bs).quotientDigits =
      Nat.ofDigits B as / Nat.ofDigits B bs := by
  exact Nat.ofDigits_digits B _

/-- With b nonzero, the remainder represents a mod b. -/
theorem exercise_3_4_1_remainder_digits (B : ℕ) (hB : 1 < B) (as bs : List ℕ)
    (hb : Nat.ofDigits B bs ≠ 0) :
    Nat.ofDigits B (exercise_3_4_1_outputs B as bs).remainderDigits =
      Nat.ofDigits B as % Nat.ofDigits B bs := by
  exact Nat.ofDigits_digits B _

/-- All output entries are legal base-B digits, not only lists with the right
numeric readout. Input leading zeroes are permitted by the source. -/
theorem exercise_3_4_1_output_digits_lt_base (B : ℕ) (hB : 1 < B)
    (as bs : List ℕ) :
    let out := exercise_3_4_1_outputs B as bs
    (∀ d ∈ out.sumDigits, d < B) ∧
    (∀ d ∈ out.differenceDigits, d < B) ∧
    (∀ d ∈ out.productDigits, d < B) ∧
    (∀ d ∈ out.quotientDigits, d < B) ∧
    (∀ d ∈ out.remainderDigits, d < B) := by
  exact ⟨fun _ hd ↦ Nat.digits_lt_base hB hd,
    fun _ hd ↦ Nat.digits_lt_base hB hd,
    fun _ hd ↦ Nat.digits_lt_base hB hd,
    fun _ hd ↦ Nat.digits_lt_base hB hd,
    fun _ hd ↦ Nat.digits_lt_base hB hd⟩

/-- The source announcement a-b has no a≥b restriction. Preserve a sign bit
and the absolute difference digits when the two unsigned inputs give a negative
result; this supplements the unsigned projection above. -/
def exercise_3_4_1_signedDifference (B : ℕ) (as bs : List ℕ) : Bool × List ℕ :=
  let a := Nat.ofDigits B as
  let b := Nat.ofDigits B bs
  if a < b then (true, Nat.digits B (b - a)) else (false, Nat.digits B (a - b))

theorem exercise_3_4_1_signedDifference_spec (B : ℕ) (hB : 1 < B) (as bs : List ℕ) :
    let out := exercise_3_4_1_signedDifference B as bs
    (if out.1 then -(Nat.ofDigits B out.2 : ℤ) else (Nat.ofDigits B out.2 : ℤ)) =
      (Nat.ofDigits B as : ℤ) - (Nat.ofDigits B bs : ℤ) ∧
    (∀ digit ∈ out.2, digit < B) ∧
    (out.1 = true ↔ Nat.ofDigits B as < Nat.ofDigits B bs) := by sorry

end Ch3

end
