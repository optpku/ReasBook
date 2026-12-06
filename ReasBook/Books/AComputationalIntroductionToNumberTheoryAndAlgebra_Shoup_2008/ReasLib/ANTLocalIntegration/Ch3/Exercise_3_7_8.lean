/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_8_Comparison
public import Mathlib.Data.Int.Basic

/-!
# Exercise 3.7.8 (source Exercise 3.18): comparing two signed integers

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 79.


The chapter stores a signed integer as a sign bit together with the base-`B` digit vector of its
magnitude. The algorithm implementing the exercise is the sign-magnitude comparison routine
`Ch3.compareSignMagnitude` (foundation module `Ch3/Exercise_3_7_8_Comparison.lean`): it reads the
two sign bits first and compares the magnitudes only when the signs agree, reversing the outcome
when both integers are negative. The three-way outcome is the canonical `Ordering`.

The canonical-comparison API on which the routine is based, the chapter's sign-magnitude data, and
the foundation owners with their specification bridge are recorded as labeled `#check` blocks. The
three explicit outcome clauses `a < b`, `a = b`, `a > b` are the atomic labeled declarations
`(1)`–`(3)`.
-/

public section

-- Exercise 3.7.8: the canonical three-way comparison API on which the sign-magnitude routine is
-- based, together with its trichotomy bridge. The routine `Ch3.compareSignMagnitude` reproduces
-- `compare a b`, and the `Ordering.Compares` API reads the three outcomes back off an `Ordering`.
#check (compare : ℤ → ℤ → Ordering)
#check cmp_compares
#check (Ordering.Compares : Ordering → ℤ → ℤ → Prop)
#check Ordering.Compares.eq_lt
#check Ordering.Compares.eq_eq
#check Ordering.Compares.eq_gt
#check Ordering.swap
#check Ordering.swap_lt
#check Ordering.swap_eq
#check Ordering.swap_gt
#check compare_iff

-- Exercise 3.7.8: the chapter's sign-magnitude data of a signed integer.
#check Int.sign
#check Int.natAbs
#check Int.baseBDigits
#check Int.baseBRepresentation

-- Exercise 3.7.8: the foundation owners of the comparison routine and their specification bridge.
#check @Ch3.compareMagnitude
#check @Ch3.compareMagnitude_def
#check @Ch3.compareMagnitude_eq_compare
#check @Ch3.compareSignMagnitude
#check @Ch3.compareSignMagnitude_def
#check @Ch3.compareSignMagnitude_eq_compare

namespace Ch3

/-- Exercise 3.7.8 (1): the sign-magnitude comparison algorithm returns `Ordering.lt` exactly when
`a < b`. -/
theorem exercise_3_7_8_lt (a b : ℤ) :
    compareSignMagnitude a.sign b.sign a.natAbs b.natAbs = Ordering.lt ↔ a < b :=
  sorry

/-- Exercise 3.7.8 (2): the sign-magnitude comparison algorithm returns `Ordering.eq` exactly when
`a = b`. -/
theorem exercise_3_7_8_eq (a b : ℤ) :
    compareSignMagnitude a.sign b.sign a.natAbs b.natAbs = Ordering.eq ↔ a = b :=
  sorry

/-- Exercise 3.7.8 (3): the sign-magnitude comparison algorithm returns `Ordering.gt` exactly when
`a > b`. -/
theorem exercise_3_7_8_gt (a b : ℤ) :
    compareSignMagnitude a.sign b.sign a.natAbs b.natAbs = Ordering.gt ↔ b < a :=
  sorry


/-- Lexicographic comparison of most-significant-first arrays of equal length. -/
def compareMostSignificantDigits : List ℕ → List ℕ → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      if a < b then .lt else if b < a then .gt else compareMostSignificantDigits as bs

/-- Canonical digit vectors have no leading zeros. Their lengths can be checked first. -/
def compareDigitArrays (as bs : List ℕ) : Ordering :=
  if as.length < bs.length then .lt
  else if bs.length < as.length then .gt
  else compareMostSignificantDigits as.reverse bs.reverse

/-- Compare the source sign bits, then the magnitude arrays. -/
def compareSignedDigitIntegers (B : ℕ) (a b : ℤ) : Ordering :=
  if a.sign < b.sign then .lt
  else if b.sign < a.sign then .gt
  else
    let magnitudeOrder := compareDigitArrays (Int.baseBDigits B a) (Int.baseBDigits B b)
    if a < 0 then magnitudeOrder.swap else magnitudeOrder

theorem compareSignedDigitIntegers_spec (B : ℕ) (hB : 1 < B) (a b : ℤ) :
    compareSignedDigitIntegers B a b = compare a b :=
  sorry


end Ch3

end
