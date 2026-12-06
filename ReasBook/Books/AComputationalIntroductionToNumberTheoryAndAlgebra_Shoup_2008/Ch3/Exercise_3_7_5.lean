/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_5_MulSub
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem

set_option linter.unusedVariables false

/-!
# Exercise 3.7.5: the multiply-subtract inner loop of the Division with Remainder Algorithm

The source (§3.3.4 Division with remainder, remark 3 on the normalized Division with Remainder
Algorithm of Fig. 3.1) describes lines 6–10, in which the multiple `qᵢ · b` of the divisor is
subtracted from the running remainder block,

`(r_{i+ℓ} ⋯ rᵢ)_B ← (r_{i+ℓ} ⋯ rᵢ)_B - qᵢ b`,

by the same pencil-and-paper borrow algorithm as §3.3.2: `carry ← 0`, then for `j = 0` to `ℓ - 1`
the
step `tmp ← r_{i+j} - qᵢ b_j + carry` reduced by `(carry, r_{i+j}) ← QuoRem(tmp, B)`, and finally
`r_{i+ℓ} ← r_{i+ℓ} + carry`. The source observes that *in each loop iteration, the value of `tmp`
lies between `-(B^2 - B)` and `B - 1`, and the value of `carry` lies between `-(B - 1)` and `0`.*

The digit routine is `Ch3.mulSub` (in `Ch3.Exercise_3_7_5_MulSub`), the little-endian
multiply-subtract recursion whose reduction step `(carry, rᵢ) ← QuoRem(rᵢ - q * bᵢ + carry, B)` is
the
chapter's `Ch3.QuoRem` on `ℤ`, and whose loop step value is `Ch3.mulSubStep`. The base-`B` digit
blocks
are mathlib's `Nat.digits` and the value they denote is `Nat.ofDigits`. The statements below split
the
source's clauses into atomic labeled declarations: the value identity for lines 6–10, the range of
the
loop step `tmp`, and the range of the running borrow `carry`.
-/

public section

-- Exercise 3.7.5: the source's block subtraction `(r_{i+ℓ} ⋯ rᵢ)_B ← (r_{i+ℓ} ⋯ rᵢ)_B - qᵢ b` and
-- its digit-level loop step, using the little-endian multiply-subtract recursion `Ch3.mulSub`.
#check Ch3.mulSub
#check Ch3.mulSub_def
#check Ch3.mulSub_nil
#check Ch3.mulSub_cons
#check Ch3.mulSubStep
#check Ch3.mulSubStep_def

-- Exercise 3.7.5: the source's reduction step `(carry, r_{i+j}) ← QuoRem(tmp, B)` is the chapter's
-- `Ch3.QuoRem` pair operation on `ℤ`, whose components are the floor quotient `tmp / B` (the new
-- borrow `carry`) and remainder `tmp % B` (the new digit `r_{i+j}`).
#check Ch3.QuoRem
#check Ch3.QuoRem_def
#check Ch3.QuoRem_fst
#check Ch3.QuoRem_snd
#check Ch3.QuoRem_spec

-- Exercise 3.7.5: the base-`B` digit vector `Nat.digits` and the value `Nat.ofDigits` it recovers.
#check Nat.digits
#check Nat.ofDigits
#check Nat.ofDigits_cons
#check Nat.ofDigits_digits

namespace Ch3

/-- Exercise 3.7.5 (1): lines 6–10 compute the source's block subtraction
`(r_{i+ℓ} ⋯ rᵢ)_B ← (r_{i+ℓ} ⋯ rᵢ)_B - qᵢ b`. Running the multiply-subtract recursion `mulSub` with
multiplier `qᵢ` and running digits `Nat.digits B m` from the divisor digits `Nat.digits B b` yields
result digits whose value is `m - qᵢ * b` whenever `qᵢ * b ≤ m`; the final borrow is the value of
the
top digit `r_{i+ℓ}` that line 10 accumulates. -/
theorem exercise_3_7_5_mul_sub_value
    (B : ℕ) (hB : 1 < B) (q m b : ℕ) (hb : (Nat.digits B b).length ≠ 0)
    (hle : q * b ≤ m) :
    Nat.ofDigits B (mulSub B q 0 (Nat.digits B m) (Nat.digits B b)).1 = m - q * b :=
  sorry

/-- Exercise 3.7.5 (2): the source's first range bound, on the loop step value `tmp`. In each
iteration of the loop in lines 7–9, with the running remainder digit `r_{i+j} < B` and the divisor
digit `b_j < B` (so `0 ≤ r_{i+j}, b_j ≤ B - 1`), the estimated quotient digit `qᵢ ≤ B - 1` (line 5),
and the running borrow `carry` between `-(B - 1)` and `0`, the step value
`tmp = r_{i+j} - qᵢ b_j + carry` lies between `-(B^2 - B)` and `B - 1`. -/
theorem exercise_3_7_5_tmp_range
    (B : ℕ) (hB : 1 < B) (q r b : ℕ) (hr : r < B) (hb : b < B) (hq : q ≤ B - 1)
    (carry : ℤ) (hcarry_lo : -(B : ℤ) + 1 ≤ carry) (hcarry_hi : carry ≤ 0) :
    -((B : ℤ) ^ 2 - (B : ℤ)) ≤ mulSubStep q r b carry ∧
      mulSubStep q r b carry ≤ (B : ℤ) - 1 :=
  sorry

/-- Exercise 3.7.5 (3): the source's second range bound, on the running borrow `carry`. Starting
from `carry = 0` (line 6) and taking the floor-quotient component `tmp / B` of the reduction step
`(carry, r_{i+j}) ← QuoRem(tmp, B)` at every iteration, the borrow stays between `-(B - 1)` and `0`.
Together with clause (2) this is the invariant that makes the range bounds of the source hold in
every loop iteration. -/
theorem exercise_3_7_5_carry_range
    (B : ℕ) (hB : 1 < B) (q r b : ℕ) (hr : r < B) (hb : b < B) (hq : q ≤ B - 1)
    (carry : ℤ) (hcarry_lo : -(B : ℤ) + 1 ≤ carry) (hcarry_hi : carry ≤ 0) :
    -(B : ℤ) + 1 ≤ mulSubStep q r b carry / (B : ℤ) ∧
      mulSubStep q r b carry / (B : ℤ) ≤ 0 :=
  sorry

end Ch3

end
