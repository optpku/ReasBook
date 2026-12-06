/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_14_DivisionCostScale
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_2_MulCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation
public import Mathlib.Data.Nat.Size

/-!
# Exercise 3.7.14: comparing the division bound `O (len b · len q)` with `O (len a · len b)`

The source note following Theorem 3.7.1 (§3.3.5 Summary) observes that the running-time bound
`O (len(b) · len(q))` of part (iii) — computing the quotient `q := a / b` and the remainder
`r := a % b` — may be significantly less than the `O (len(a) · len(b))` bound of part (ii), and
records the mnemonic that "the time to compute the quotient and remainder is roughly the same as the
time to compute the product `b * q` appearing in the equality `a = b * q + r`".

The two clauses are formalized over the unsigned operands `a b q r : ℕ` of the digit algorithm (so
that `len` is mathlib's bit length `Nat.size`, matching the chapter's `Int.bitLength` owner):

* `divRemQuotientLenProduct_le_mulLen` — the part-(iii) scale `len b * len q` is at most the
  part-(ii) scale `len a * len b`. The source says "may be significantly less", which is not a
  universal strict inequality, so this is the faithful non-strict reading: an upper bound on
  `len q` by `len a` (`Nat.size_le_size`, via `a = b * (a / b) + a % b`) gives the comparison, and
  strictness is deliberately not asserted.
* `divRemCost_le_schoolbookMulCost` — the part-(iii) cost scale is at most the schoolbook
  multiplication step count `Ch3.schoolbookMulStepCount (len b) (len q)` of the product `b * q`,
  the chapter's concrete cost owner for the multiplication `b · q`.
-/

public section

namespace Ch3

/-- Exercise 3.7.14 (1): the running-time bound `O (len b · len q)` of Theorem 3.7.1(iii) is at
most the `O (len a · len b)` bound of part (ii), i.e. the note's
"may be significantly less than the
bound `O (len(a) len(b))`". For `b > 0` the quotient `q = a / b` satisfies `len q ≤ len a`
(`Nat.size_le_size`, using `a = b * (a / b) + a % b`), so the digit-parameter scale
`Ch3.divRemQuotientLenProduct b (a / b) = len b * len q` is bounded by `len a * len b`. -/
theorem divRemQuotientLenProduct_le_mulLen (a b : ℕ) (hb : 0 < b) :
    divRemQuotientLenProduct b (a / b) ≤ max 1 a.size * max 1 b.size :=
  sorry

/-- Exercise 3.7.14 (2): the mnemonic that "the time to compute the quotient and remainder is
roughly the same as the time to compute the product `b * q`": the part-(iii) digit-parameter scale
`Ch3.divRemQuotientLenProduct b q = len b * len q` is at most the schoolbook multiplication step
count `Ch3.schoolbookMulStepCount (len b) (len q)` of the product `b * q`. -/
theorem divRemCost_le_schoolbookMulCost (b q : ℕ) :
    divRemQuotientLenProduct b q ≤ schoolbookMulStepCount (max 1 b.size) (max 1 q.size) :=
  sorry

-- Canonical Lean anchors for the item: the chapter's `len` owner and its two readings, the
-- division-with-remainder API, and the chapter's multiplication-cost owner and its bound.
#check Nat.size
#check Nat.size_le
#check Nat.size_le_size
#check _root_.Int.bitLength
#check Nat.div_add_mod
#check Nat.mod_lt
#check schoolbookMulStepCount
#check schoolbookMulWorkBound

end Ch3

end
