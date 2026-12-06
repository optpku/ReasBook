/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_3_MulStep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem

set_option linter.style.longLine false

/-!
# Remark 3.7.3: the digit ranges of the schoolbook-multiplication inner loop

The source (§3.3.3 Multiplication) takes the base-`B` representations `a = (a_{k-1} ⋯ a_0)_B` and
`b = (b_{ℓ-1} ⋯ b_0)_B` of two unsigned integers with `k ≥ 1` and `ℓ ≥ 1`, and computes
`c = a · b = (c_{k+ℓ-1} ⋯ c_0)_B` by the "paper-and-pencil" schoolbook algorithm: zero the
`k + ℓ` output digits, then for `i = 0, …, k - 1` set `carry ← 0` and for `j = 0, …, ℓ - 1`
iterate

```
tmp ← a_i * b_j + c_{i+j} + carry
(carry, c_{i+j}) ← QuoRem(tmp, B)
```

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 75.



The intermediate value `tmp` is the `ℤ`-valued loop step value `Ch3.schoolbookMulStep` of the
sibling module `Ch3.Remark_3_7_3_MulStep`, and the reduction `(carry, c_{i+j}) ← QuoRem(tmp, B)` is
the
chapter's `Ch3.QuoRem`, whose components are the floor quotient `tmp / B` (`Int.ediv`, the new
carry) and remainder `tmp % B` (`Int.emod`, the new digit). The base-`B` digit vectors are mathlib's
`Nat.digits`/`Nat.ofDigits`. This target records the two labeled clauses of the remark as atomic
declarations with the source's base-`B` digit hypotheses, plus a `#check` block tying the loop step
and the reduction to that shared API.
-/

public section

-- Remark 3.7.3: the source's inner-loop step `tmp ← a_i * b_j + c_{i+j} + carry` and its reduction
-- step `(carry, c_{i+j}) ← QuoRem(tmp, B)`, owned by `Ch3.Remark_3_7_3_MulStep` and the chapter's
-- `Ch3.QuoRem` pair operation.
#check Ch3.schoolbookMulStep
#check Ch3.schoolbookMulStep_def
#check Ch3.schoolbookMulStep_newCarry
#check Ch3.schoolbookMulStep_carry_range
#check Ch3.schoolbookMulStep_tmp_range

#check Ch3.QuoRem
#check Ch3.QuoRem_def
#check Ch3.QuoRem_fst
#check Ch3.QuoRem_snd
#check Ch3.QuoRem_spec

-- Remark 3.7.3: the base-`B` digit vectors `Nat.digits` (little-endian) and the value
-- `Nat.ofDigits` they recover.
#check Nat.digits
#check Nat.ofDigits
#check Nat.ofDigits_cons
#check Nat.ofDigits_digits

namespace Ch3

/-- Remark 3.7.3 (1): at every step of the schoolbook-multiplication inner loop the running carry
lies between `0` and `B - 1`. The incoming value `carry` and the operands `a = a_i`, `b = b_j`,
`c = c_{i+j}` are base-`B` digits in `[0, B - 1]`, and the new carry after the reduction
`(carry, c_{i+j}) ← QuoRem(tmp, B)` is the quotient component
`schoolbookMulStep a b c carry / B`. -/
theorem remark_3_7_3_carry_range (B : ℕ) (hB : 1 < B) (a b c carry : ℤ)
    (ha : 0 ≤ a) (haB : a ≤ (B : ℤ) - 1) (hb : 0 ≤ b) (hbB : b ≤ (B : ℤ) - 1)
    (hc : 0 ≤ c) (hcB : c ≤ (B : ℤ) - 1) (hcarry : 0 ≤ carry)
    (hcarryB : carry ≤ (B : ℤ) - 1) :
    0 ≤ schoolbookMulStep a b c carry / (B : ℤ) ∧
      schoolbookMulStep a b c carry / (B : ℤ) ≤ (B : ℤ) - 1 :=
  sorry

/-- Remark 3.7.3 (2): at every step of the schoolbook-multiplication inner loop the value
`tmp = a_i * b_j + c_{i+j} + carry` lies between `0` and `B ^ 2 - 1`. The incoming `carry` and the
operands `a = a_i`, `b = b_j`, `c = c_{i+j}` are base-`B` digits in `[0, B - 1]`, and `tmp` is the
loop step value `schoolbookMulStep a b c carry`. -/
theorem remark_3_7_3_tmp_range (B : ℕ) (hB : 1 < B) (a b c carry : ℤ)
    (ha : 0 ≤ a) (haB : a ≤ (B : ℤ) - 1) (hb : 0 ≤ b) (hbB : b ≤ (B : ℤ) - 1)
    (hc : 0 ≤ c) (hcB : c ≤ (B : ℤ) - 1) (hcarry : 0 ≤ carry)
    (hcarryB : carry ≤ (B : ℤ) - 1) :
    0 ≤ schoolbookMulStep a b c carry ∧ schoolbookMulStep a b c carry ≤ (B : ℤ) ^ 2 - 1 :=
  sorry

end Ch3

end
