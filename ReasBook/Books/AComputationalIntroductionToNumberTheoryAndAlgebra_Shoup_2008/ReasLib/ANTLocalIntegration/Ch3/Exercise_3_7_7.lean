/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_7_Signed
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1_AddCarry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_6_1_BorrowSub
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem
public import Mathlib.Data.Int.DivMod

/-!
# Exercise 3.7.7 (source Exercise 3.17): arithmetic on signed integers

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 79.






The chapter stores a signed integer as a sign bit together with the base-`B` digit vector of its
magnitude (`Int.BaseBRepresentation`, `Int.signDigit`, `Int.baseBDigits`). The algorithms
implementing the exercise are the signed sign-magnitude routines `Ch3.signedAdd`, `Ch3.signedSub`,
`Ch3.signedMul`, and `Ch3.signedDivRem` (foundation module `Ch3/Exercise_3_7_7_Signed.lean`): each
strips its operands to magnitudes and sign bits, calls the corresponding §3.3 unsigned subroutine on
the digit vectors `Nat.digits B ·` — `Ch3.addCarry`, `Ch3.borrowSub`, the schoolbook accumulation,
`Ch3.divRem` — reads back the magnitude `Nat.ofDigits B ·`, and attaches the result sign.

This file records the source-founded clauses as atomic statements: value correctness of addition,
subtraction, and multiplication, the floor quotient/remainder pair `Ch3.QuoRem a b`, and
leading-zero stripping of the stored digits. The base side condition is `1 < B` (`B ≥ 2`; the base
is a power of two). Division uses the chapter's floor convention (`Ch3.QuoRem`, mathlib's
`Int.ediv`/`Int.emod`) and assumes only a non-zero divisor (`hb : b ≠ 0`). The result-sign clauses
and the componentwise quotient/remainder projections are already provided by
`Ch3.signedAdd_sign`/`signedSub_sign`/`signedMul_sign`, `Ch3.signedDivRem_fst`/`_snd`,
`Ch3.signedDivRem_remainder_nonneg`/`_lt`, and `Ch3.signedDigits_eq_baseBDigits`; only the
sign-symmetry of `signedDigits` is added below as an unlabeled helper.
-/

public section

-- Unsigned subroutines called by the signed algorithms, matching the source's
-- "using the above algorithms for unsigned integers as subroutines".
#check Ch3.addCarry
#check Ch3.addDigitCount
#check Ch3.borrowSub
#check Ch3.subDigitCount
#check Ch3.divRemStrategy
#check Ch3.schoolbookMultiply

-- The chapter's floor quotient/remainder pair `(⌊a/b⌋, a mod b)` on `ℤ`, the operation that
-- division with remainder must compute.
#check Ch3.QuoRem
#check Ch3.QuoRem_spec

-- The sign-and-digit representation of a signed integer and its strip normalization, the data
-- the algorithms operate on.
#check Int.BaseBRepresentation
#check Int.baseBRepresentation
#check Int.signDigit
#check Int.baseBDigits
#check Int.baseBDigits_getLast_ne_zero

-- The signed sign-magnitude routines that implement the exercise and their companion lemmas.
#check @Ch3.signedMagnitude
#check @Ch3.signedAdd
#check @Ch3.signedAdd_spec
#check @Ch3.signedSub
#check @Ch3.signedSub_spec
#check @Ch3.signedMul
#check @Ch3.signedMul_spec
#check @Ch3.signedDivRem
#check @Ch3.signedDivRem_spec
#check @Ch3.signedDigits
#check @Ch3.signedDigits_getLast_ne_zero

namespace Ch3

/-- Exercise 3.7.7 (1): the algorithm for addition of arbitrary signed integers. The routine
`signedAdd` runs the unsigned §3.3.1 addition subroutine `Ch3.addCarry` on the magnitude digit
vectors `Nat.digits B ·`, reads back the magnitude `Nat.ofDigits B ·`, and attaches the result sign
bit; it correctly computes the sum `a + b`. -/
theorem exercise_3_7_7_add (B : ℕ) (hB : 1 < B) (a b : ℤ) :
    signedAdd B a b = a + b :=
  sorry

/-- Exercise 3.7.7 (2): the algorithm for subtraction of arbitrary signed integers. The routine
`signedSub` runs the unsigned §3.3.2 subtraction subroutine `Ch3.borrowSub` on the magnitude digit
vectors, subtracting the smaller magnitude from the larger, and attaches the result sign bit; it
correctly computes the difference `a - b`. -/
theorem exercise_3_7_7_sub (B : ℕ) (hB : 1 < B) (a b : ℤ) :
    signedSub B a b = a - b :=
  sorry

/-- Exercise 3.7.7 (3): the algorithm for multiplication of arbitrary signed integers. The routine
`signedMul` runs the unsigned §3.3.3 schoolbook accumulation on the magnitude digit vectors, reads
back the magnitude `Nat.ofDigits B ·`, and attaches the product sign bit (the sign of the true
product); it correctly computes the product `a · b`. -/
theorem exercise_3_7_7_mul (B : ℕ) (hB : 1 < B) (a b : ℤ) :
    signedMul B a b = a * b :=
  sorry

/-- Exercise 3.7.7 (4): the algorithm for division with remainder of arbitrary signed integers.
For a non-zero divisor `b`, `signedDivRem` runs the unsigned §3.3.4 Division with Remainder
Algorithm `Ch3.divRem` on the magnitude digits and applies the floor sign; the quotient `⌊a/b⌋`
and remainder `a mod b` together form the chapter's floor pair `Ch3.QuoRem a b`. -/
theorem exercise_3_7_7_divRem (B : ℕ) (hB : 1 < B) (a b : ℤ) (hb : b ≠ 0) :
    signedDivRem B a b = Ch3.QuoRem a b :=
  sorry

/-- Exercise 3.7.7 (5): leading-zero stripping in the results. When `n` is non-zero the high-order
digit of the stored vector `signedDigits B n` is non-zero, so no leading zero digits remain. -/
theorem exercise_3_7_7_strip_leading_zeros (B : ℕ) (n : ℤ) (hn : n ≠ 0)
    (h : signedDigits B n ≠ []) :
    (signedDigits B n).getLast h ≠ 0 :=
  sorry

/-- The stored digit vector `signedDigits B n` depends only on the magnitude, so a signed integer
and its negative share the same stripped digits. -/
theorem signedDigits_neg (B : ℕ) (n : ℤ) :
    signedDigits B (-n) = signedDigits B n :=
  sorry

end Ch3

end
