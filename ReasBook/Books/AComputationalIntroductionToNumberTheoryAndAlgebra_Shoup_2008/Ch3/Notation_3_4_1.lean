/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-!
# Notation 3.4.1: the sign-and-base-`B`-digit representation of a large integer

The source records how integers are represented in memory for the §3.3 arithmetic algorithms:
"we shall represent large integers as vectors of digits in some base `B`, along with a bit
indicating the sign", so that for `a : ℤ`,

`a = ±∑ i < k, aᵢ · B ^ i = ±(a (k - 1) ⋯ a 1 a 0)_B`, with `0 ≤ aᵢ < B`,

and where, "to ensure a unique representation, if `a` is non-zero, then the high-order digit
`a (k - 1)` in this representation should be non-zero".

This is exactly the standing §3.3 representation already owned by the reusable foundation module
`Ch3.Remark_3_7_9_Representation`, so the item is a pure canonical-reuse record rather than a new
definition: `Int.BaseBRepresentation B a` is the data structure bundling a sign bit `sign` with a
base-`B` digit vector `digits`, and `Int.baseBRepresentation B hB a` is its canonical data-carrying
inhabitant (sign `Int.sign a`, digits `Nat.digits B a.natAbs`). The source's two defining clauses
are already the canonical companions `Int.baseBRepresentation_value_eq` (reconstruction) and
`Int.baseBDigits_getLast_ne_zero` (the non-zero high-order digit of a non-zero `a`), so they are
referenced here rather than restated. The standing base side condition is `1 < B` (`B ≥ 2`; the
base is a power of two, Remark 3.4.1).
-/

public section

/- Notation 3.4.1: the sign-and-base-`B`-digit representation of a large integer. The source fixes
the in-memory data structure for `a : ℤ` — a "sign bit" together with the vector of base-`B` digits
`a 0, …, a (k - 1)` of `a = ±(a (k - 1) ⋯ a 1 a 0)_B`, with `0 ≤ aᵢ < B`, and the uniqueness
convention that the high-order digit of a non-zero `a` is non-zero. This is a pure canonical-reuse
record: the data owner `Int.BaseBRepresentation B a`, its canonical inhabitant
`Int.baseBRepresentation B hB a`, the base-`B` digit reads `Int.baseBDigits` / `Int.baseBDigit` /
`Int.baseBDigitCount` / `Int.signDigit`, and the two defining clauses
`Int.baseBRepresentation_value_eq` (reconstruction) and `Int.baseBDigits_getLast_ne_zero` (non-zero
high-order digit) all already live in `Ch3.Remark_3_7_9_Representation`, so the canonical Lean
anchors are listed below rather than restated as new declarations. -/
#check Int.BaseBRepresentation
#check Int.baseBRepresentation
#check Int.signDigit
#check Int.baseBDigits
#check Int.baseBDigit
#check Int.baseBDigitCount
#check Int.baseBDigits_lt_base
#check Int.baseBRepresentation_value_eq
#check Int.baseBDigits_getLast_ne_zero
#check Nat.ofDigits
#check Int.sign

end
