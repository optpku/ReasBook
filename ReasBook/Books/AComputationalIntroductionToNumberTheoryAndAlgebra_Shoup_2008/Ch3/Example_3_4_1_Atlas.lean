/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_4_1_Digits
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Example 3.4.1: high-order normalization of unsigned digit vectors

The §3.3 arithmetic algorithms operate on little-endian vectors of base-`B` digits, and the source
does not require the high-order input or output digit to be non-zero. The existing owner
`Ch3.UnsignedBaseBRepresentation` stores such vectors together with their value; this module adds
one genuinely absent executable operation, dropping the high-order (trailing, in little-endian
order) zero digits of a word, with its value-preservation law
`Ch3.UnsignedBaseBRepresentation.ofDigits_stripLeadingZeros`.

It also defines `Ch3.hasWordBits`, the capacity predicate for a built-in signed integer type of
`w` bits, i.e. one holding exactly the integers with `x.natAbs < 2 ^ w`, and exposes its defining
equation as `Ch3.hasWordBits_iff`. With the base convention `B = 2 ^ (w / 2)` this is the
source's requirement of holding every integer of absolute value below `B ^ 2`.
-/

public section

namespace Ch3

namespace UnsignedBaseBRepresentation

/-- Drop the high-order (trailing, in little-endian order) zero digits of a digit vector; the
all-zero word becomes the empty vector. This is the executable "take proper care of the high-order
digit" normalization. -/
def stripLeadingZeros : List ℕ → List ℕ
  | [] => []
  | d :: ds => (d :: ds).reverse.dropWhile (· = 0) |>.reverse

/-- Stripping high-order zeros preserves the value read in any base, with no side condition
needed. -/
theorem ofDigits_stripLeadingZeros (B : ℕ) (ds : List ℕ) :
    Nat.ofDigits B (stripLeadingZeros ds) = Nat.ofDigits B ds :=
  sorry

end UnsignedBaseBRepresentation

/-- The signed integers representable in a word of `w` bits: those with `x.natAbs < 2 ^ w`. With
`B = 2 ^ (w / 2)` this is the source's requirement for a built-in signed integer type that can
hold every integer of absolute value less than `B ^ 2`. -/
def hasWordBits (w : ℕ) (x : ℤ) : Prop :=
  x.natAbs < 2 ^ w

/-- The defining equation of the capacity predicate: an integer `x` lies in a `w`-bit signed word
exactly when its absolute value is less than `2 ^ w`. -/
theorem hasWordBits_iff (w : ℕ) (x : ℤ) : hasWordBits w x ↔ x.natAbs < 2 ^ w :=
  sorry

end Ch3

end
