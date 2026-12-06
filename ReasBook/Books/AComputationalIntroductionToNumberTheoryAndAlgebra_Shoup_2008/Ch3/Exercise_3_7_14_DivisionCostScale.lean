/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size

/-!
# The `len(b) · len(q)` scale of the division-with-remainder running time

This module is the reusable foundation for `Ch3/Exercise_3_7_14.lean` (source note after
Theorem 3.7.1, §3.3.5 Summary). Theorem 3.7.1(iii) states that for `b ≠ 0` the quotient
`q := a / b` and the remainder `r := a % b` can be computed in time `O (len(b) · len(q))`, and the
note observes that this bound may be significantly less than the
`O (len(a) · len(b))` bound of part (ii).

The reusable primitives are the two `ℕ`-valued digit-parameter scales appearing in that
discussion.
The chapter's length function on unsigned operands is `max 1 (Nat.size n)`
(the size of the zero representation is one), so the scale of part (iii)
is
`max 1 b.size * max 1 q.size` and the scale of the product `b · q` is `max 1 b.size * max 1 q.size`.
Both are kept as explicit `ℕ`-valued data; only their defining equations are deferred.
-/

namespace Ch3

public section

/-- The digit-parameter scale `len b * len q` of Theorem 3.7.1(iii): the running-time bound of
division with remainder is `O` of the product of the digit lengths of the divisor `b` and the
quotient `q`. On `ℕ` the chapter's `len` is mathlib's bit length `Nat.size`, so the scale of
`b q : ℕ` is `max 1 b.size * max 1 q.size`. -/
def divRemQuotientLenProduct (b q : ℕ) : ℕ :=
  max 1 b.size * max 1 q.size

/-- Defining equation of the part-(iii) scale: `divRemQuotientLenProduct b q` is the product
`max 1 b.size * max 1 q.size` of the digit lengths of `b` and `q`. -/
theorem divRemQuotientLenProduct_def (b q : ℕ) :
    divRemQuotientLenProduct b q = max 1 b.size * max 1 q.size :=
  sorry

/-- The digit-parameter scale `len b * len q` of the product `b * q` appearing in the equality
`a = b * q + r`: the running-time bound of computing that product is `O` of the product of the digit
lengths of the two operands `b` and `q`. On `ℕ` the chapter's `len` is `Nat.size`, so the scale of
`b q : ℕ`
is `max 1 b.size * max 1 q.size`. -/
def divRemProductLenProduct (b q : ℕ) : ℕ :=
  max 1 b.size * max 1 q.size

/-- Defining equation of the product scale: `divRemProductLenProduct b q` is the product
`max 1 b.size * max 1 q.size` of the digit lengths of the two operands `b` and `q`. -/
theorem divRemProductLenProduct_def (b q : ℕ) :
    divRemProductLenProduct b q = max 1 b.size * max 1 q.size :=
  sorry

end

end Ch3
