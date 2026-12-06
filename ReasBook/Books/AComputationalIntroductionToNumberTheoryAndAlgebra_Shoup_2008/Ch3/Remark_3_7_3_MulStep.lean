/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem

set_option linter.style.longLine false

/-!
# The schoolbook-multiplication inner-loop step value and its digit ranges

Reusable foundation for `Ch3/Remark_3_7_3.lean` (source Remark 3.7.3, §3.3.3 Multiplication). The
source takes the base-`B` representations `a = (a_{k-1} ⋯ a_0)_B` and `b = (b_{ℓ-1} ⋯ b_0)_B` of
two unsigned integers and computes `c = a · b = (c_{k+ℓ-1} ⋯ c_0)_B` by the schoolbook algorithm whose
inner loop, for `i = 0, …, k - 1` and `j = 0, …, ℓ - 1`, performs

```
tmp ← a_i * b_j + c_{i+j} + carry
(carry, c_{i+j}) ← QuoRem(tmp, B)
```

The source then observes that at every step the running `carry` lies between `0` and `B - 1`, and
the intermediate value `tmp` lies between `0` and `B ^ 2 - 1`.

The owner here is the `ℤ`-valued loop step value
`Ch3.schoolbookMulStep a b c carry = a * b + c + carry`, the value `tmp` assigned before the
reduction. It is pure computable data with no proof
obligation. The source's reading of the reduction step through `(carry, c_{i+j}) ← QuoRem(tmp, B)` is
supplied by the companion `Ch3.schoolbookMulStep_newCarry`, which connects the new carry to the
chapter's `Ch3.QuoRem` quotient component. The two range facts are `Ch3.schoolbookMulStep_tmp_range`
and `Ch3.schoolbookMulStep_carry_range`, stated with the source's hypotheses: all operands are
base-`B` digits in `[0, B - 1]` and the incoming carry is a base-`B` digit.

The base-`B` digit vectors themselves are mathlib's `Nat.digits`/`Nat.ofDigits`, and the reduction
step is the chapter's `Ch3.QuoRem`; neither is redefined here. This mirrors the repository's
`Ch3.mulSubStep`/`Ch3.mulSub` foundation for the multiply-subtract loop of Exercise 3.7.5.
-/

public section

namespace Ch3

/-- Remark 3.7.3, the inner-loop step value: `schoolbookMulStep a b c carry = a * b + c + carry`,
the value `tmp` assigned in the schoolbook multiplication's inner loop,
`tmp ← a_i * b_j + c_{i+j} + carry`, as an integer before it is reduced by
`(carry, c_{i+j}) ← QuoRem(tmp, B)`. Here `a` is a multiplicand digit `a_i`, `b` a multiplier
digit `b_j`, `c` the running output digit `c_{i+j}`, and `carry` the incoming running carry. -/
def schoolbookMulStep (a b c carry : ℤ) : ℤ :=
  a * b + c + carry

/-- The unfolding companion for `schoolbookMulStep`, exposing the loop step value
`schoolbookMulStep a b c carry = a * b + c + carry`. This is the projection normal form downstream
users rewrite with. -/
theorem schoolbookMulStep_def (a b c carry : ℤ) :
    schoolbookMulStep a b c carry = a * b + c + carry :=
  sorry

/-- Remark 3.7.3, the reduction-step reading: the new carry produced by
`(carry, c_{i+j}) ← QuoRem(tmp, B)` is the floor-quotient component `tmp / B` of the chapter's
`Ch3.QuoRem` applied to the loop value `tmp = schoolbookMulStep a b c carry`, i.e.
`schoolbookMulStep a b c carry / (B : ℤ)`. -/
theorem schoolbookMulStep_newCarry (B : ℕ) (a b c carry : ℤ) :
    schoolbookMulStep a b c carry / (B : ℤ) =
      (Ch3.QuoRem (schoolbookMulStep a b c carry) (B : ℤ)).1 :=
  sorry

/-- Remark 3.7.3 (1): at every step of the schoolbook multiplication's inner loop, the new running
carry — the floor-quotient component `tmp / B` of `(carry, c_{i+j}) ← QuoRem(tmp, B)` applied to
`tmp = schoolbookMulStep a b c carry` — lies between `0` and `B - 1`, assuming the multiplicand
digit `a`, multiplier digit `b`, running output digit `c`, and incoming carry are all base-`B`
digits in `[0, B - 1]` and `1 < B`. -/
theorem schoolbookMulStep_carry_range (B : ℕ) (hB : 1 < B) (a b c carry : ℤ)
    (ha : 0 ≤ a) (haB : a ≤ (B : ℤ) - 1) (hb : 0 ≤ b) (hbB : b ≤ (B : ℤ) - 1)
    (hc : 0 ≤ c) (hcB : c ≤ (B : ℤ) - 1) (hcarry : 0 ≤ carry)
    (hcarryB : carry ≤ (B : ℤ) - 1) :
    0 ≤ schoolbookMulStep a b c carry / (B : ℤ) ∧
      schoolbookMulStep a b c carry / (B : ℤ) ≤ (B : ℤ) - 1 :=
  sorry

/-- Remark 3.7.3 (2): at every step of the schoolbook multiplication's inner loop, the value
`tmp = schoolbookMulStep a b c carry = a_i * b_j + c_{i+j} + carry` lies between `0` and `B ^ 2 - 1`,
assuming the multiplicand digit `a`, multiplier digit `b`, running output digit `c`, and incoming
carry are all base-`B` digits in `[0, B - 1]` and `1 < B`. -/
theorem schoolbookMulStep_tmp_range (B : ℕ) (hB : 1 < B) (a b c carry : ℤ)
    (ha : 0 ≤ a) (haB : a ≤ (B : ℤ) - 1) (hb : 0 ≤ b) (hbB : b ≤ (B : ℤ) - 1)
    (hc : 0 ≤ c) (hcB : c ≤ (B : ℤ) - 1) (hcarry : 0 ≤ carry)
    (hcarryB : carry ≤ (B : ℤ) - 1) :
    0 ≤ schoolbookMulStep a b c carry ∧ schoolbookMulStep a b c carry ≤ (B : ℤ) ^ 2 - 1 :=
  sorry

end Ch3

end
