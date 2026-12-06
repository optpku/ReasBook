/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Example_3_4_1_Atlas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-!
# Example 3.4.1: unsigned digit vectors, non-normalized digits, and a `2 ^ 15` base

The example is a discussion of how §3.3's algorithms act on base-`B` digit vectors: digits need not
be normalized (high-order zero digits are allowed on input and output), the algorithms adapt to
signed integers, and they can run on a built-in signed integer type holding all absolute values
below `B ^ 2` — for a typical 32-bit `int` one may take `B = 2 ^ 15`.

Reusable API for these clauses:

- `Ch3.UnsignedBaseBRepresentation` stores unsigned digit vectors that may have high-order zeros.
- `Ch3.UnsignedBaseBRepresentation.ofDigits_stripLeadingZeros` shows that stripping high-order
  zeros preserves the represented value.
- `Int.BaseBRepresentation` (from `Ch3.Remark_3_7_9_Representation`) is the signed
  sign-and-magnitude owner used for the adaptation to arbitrary signed integers.
- `Ch3.hasWordBits` with `Ch3.hasWordBits_iff` is the capacity predicate for a `w`-bit signed
  word.

The labeled example below states the concrete capacity clause for `B = 2 ^ 15`.
-/

public section

/-- Example 3.4.1: with the base `B = 2 ^ 15` suggested for a typical 32-bit `int`, we have
`B ^ 2 = 2 ^ 30`, so every signed integer of absolute value less than `B ^ 2` is represented by
the built-in signed integer type (whose capacity is `Ch3.hasWordBits 32`). -/
theorem example_3_4_1_capacity (x : ℤ) (hx : x.natAbs < (2 ^ 15) ^ 2) : Ch3.hasWordBits 32 x :=
  sorry

/-- Example 3.4.1: the concrete base `B = 2 ^ 15` is admissible for a typical 32-bit `int`,
since `B ^ 2 = 2 ^ 30` lies below the capacity `2 ^ 32` of that built-in type. -/
theorem example_3_4_1_base_sq_lt : (2 ^ 15) ^ 2 < 2 ^ 32 :=
  sorry

end
