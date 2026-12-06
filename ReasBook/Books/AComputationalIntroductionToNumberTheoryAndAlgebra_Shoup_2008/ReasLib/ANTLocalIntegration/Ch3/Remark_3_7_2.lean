/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_2_MulCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_3_MulStep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1

/-!
# Remark 3.7.2: the schoolbook multiplication of two unsigned integers runs in time `O (k · ℓ)`

The source (§3.3.3 Multiplication) takes the base-`B` representations `a = (a_{k-1} ⋯ a_0)_B` and
`b = (b_{ℓ-1} ⋯ b_0)_B` of two unsigned integers with `k ≥ 1` and `ℓ ≥ 1`, and computes the
base-`B` representation `c = a · b = (c_{k+ℓ-1} ⋯ c_0)_B` by the standard "paper-and-pencil"
schoolbook algorithm: zero the `k + ℓ` output digits, then for `i = 0, …, k - 1` set `carry ← 0` and
for `j = 0, …, ℓ - 1` iterate

```
tmp ← a_i * b_j + c_{i+j} + carry
(carry, c_{i+j}) ← QuoRem(tmp, B)
```

followed by `c_{i+ℓ} ← carry`. The source concludes that the product "may be computed in time
`O (k · ℓ)`", and notes that at every step the value of `carry` lies between `0` and `B - 1`, and the
value of `tmp` lies between `0` and `B ^ 2 - 1`.

The concrete reusable cost data — the `k * ℓ` inner digit products, the `k * ℓ` reduction/column
steps, the total step count, and the explicit `O (k · ℓ)` right-hand side — live in
`Ch3.Remark_3_7_2_MulCost`. This target file records the labeled source-facing entry (the estimate
at the source's digit parameters), the two operations of the inner loop — the `tmp` update
`schoolbookMulTmpStep_eq` and the reduction step `schoolbookMulQuoRem_eq` — expressed through the
chapter's loop step `Ch3.schoolbookMulStep`, the pair operation `Ch3.QuoRem`, and mathlib's base-`B`
digit API `Nat.digits`/`Nat.ofDigits`, and the source's `carry`/`tmp` digit-range facts. The estimate is stated with exact `Nat` quantities cast into `ℤ`,
since mathlib's `Asymptotics.IsBigO` over `ℤ` is the canonical owner of the `O`-notation while `ℕ`
carries no norm instance; as in `Ch3/Remark_3_3_4.lean`, the chapter works up to big-O estimates.
-/

open Filter Asymptotics

namespace Ch3

public section

/-- Remark 3.7.2: the schoolbook multiplication of two unsigned integers with `k` and `ℓ` base-`B`
digits runs in time `O (k · ℓ)`. The underlying computation is the source's paper-and-pencil
algorithm on `a = (a_{k-1} ⋯ a_0)_B` and `b = (b_{ℓ-1} ⋯ b_0)_B` producing
`c = a · b = (c_{k+ℓ-1} ⋯ c_0)_B`, and the estimate is stated for the concrete step count
`Ch3.schoolbookMulStepCount k ℓ` against the digit-parameter product `k * ℓ`. -/
theorem schoolbookMulStepCount_spec (k ℓ : ℕ) :
    schoolbookMulStepCount k ℓ ≤ schoolbookMulWorkBound k ℓ :=
  sorry

/-- Bridge for the inner loop of Remark 3.7.2: the source's reduction step
`(carry, c_{i+j}) ← QuoRem(tmp, B)` for
one pair of indices: with the multiplicand digit `a_i`, multiplier digit `b_j`, running output
digit `c_{i+j}`, and incoming `carry`, the loop value `tmp = a_i * b_j + c_{i+j} + carry` splits
under the chapter's `Ch3.QuoRem` into the new carry `tmp / B` and the new output digit `tmp % B`,
so that `tmp = (tmp / B) * B + tmp % B`. All four operands are required base-`B` digits in
`[0, B - 1]` with `1 < B`, exactly the source's standing setup for the algorithm. -/
theorem schoolbookMulQuoRem_eq (B : ℕ) (hB : 1 < B) (a_i b_j c_ij carry : ℤ)
    (ha : 0 ≤ a_i) (haB : a_i ≤ (B : ℤ) - 1) (hb : 0 ≤ b_j) (hbB : b_j ≤ (B : ℤ) - 1)
    (hc : 0 ≤ c_ij) (hcB : c_ij ≤ (B : ℤ) - 1) (hcarry : 0 ≤ carry)
    (hcarryB : carry ≤ (B : ℤ) - 1) :
    (Ch3.QuoRem (a_i * b_j + c_ij + carry) (B : ℤ)).1 =
        (a_i * b_j + c_ij + carry) / (B : ℤ) ∧
      (Ch3.QuoRem (a_i * b_j + c_ij + carry) (B : ℤ)).2 =
        (a_i * b_j + c_ij + carry) % (B : ℤ) ∧
      (a_i * b_j + c_ij + carry) =
        (Ch3.QuoRem (a_i * b_j + c_ij + carry) (B : ℤ)).1 * (B : ℤ) +
          (Ch3.QuoRem (a_i * b_j + c_ij + carry) (B : ℤ)).2 :=
  sorry

/-- Bridge for the inner loop of Remark 3.7.2: the `tmp` update, namely the source's
`tmp ← a_i * b_j + c_{i+j} + carry` value is the chapter's loop step value
`Ch3.schoolbookMulStep a_i b_j c_{i+j} carry` (owned by the sibling
`Ch3/Remark_3_7_3_MulStep.lean`), reading `a_i` as a multiplicand digit, `b_j` as a multiplier
digit, `c_{i+j}` as the running output digit, and `carry` as the incoming carry. -/
theorem schoolbookMulTmpStep_eq {B : ℕ} {a_i b_j c_ij carry : ℤ} (hB : 1 < B)
    (ha : 0 ≤ a_i) (haB : a_i ≤ (B : ℤ) - 1) (hb : 0 ≤ b_j) (hbB : b_j ≤ (B : ℤ) - 1)
    (hc : 0 ≤ c_ij) (hcB : c_ij ≤ (B : ℤ) - 1) (hcarry : 0 ≤ carry)
    (hcarryB : carry ≤ (B : ℤ) - 1) :
    a_i * b_j + c_ij + carry = Ch3.schoolbookMulStep a_i b_j c_ij carry :=
  sorry

/-- The inner product of the source's algorithm: the digit product `a_i * b_j` of the base-`B`
digits `a_i` and `b_j` is `Nat.mul_ofDigits`, the value of multiplying the single-digit vector
`[b_j]` by the digit `a_i`. This is the source's step `tmp` before the reduction, read through the
chapter's base-`B` digit API. -/
theorem schoolbookMulDigitProduct_eq_mul_ofDigits {B a_i b_j : ℕ} (hB : 1 < B)
    (ha : a_i < B) (hb : b_j < B) :
    a_i * Nat.ofDigits B [b_j] = Nat.ofDigits B (List.map (fun x ↦ a_i * x) [b_j]) :=
  sorry


/-- The book's two digit loops on the initialized output array. -/
def schoolbookMultiply (B : ℕ) (as bs : List ℕ) : List ℕ := Id.run do
  let a := as.toArray
  let b := bs.toArray
  let mut c := Array.replicate (a.size + b.size) 0
  for i in [:a.size] do
    let mut carry := 0
    for j in [:b.size] do
      let tmp := a[i]! * b[j]! + c[i + j]! + carry
      c := c.set! (i + j) (tmp % B)
      carry := tmp / B
    c := c.set! (i + b.size) carry
  return c.toList

theorem schoolbookMultiply_spec (B : ℕ) (hB : 1 < B) (as bs : List ℕ)
    (ha : ∀ digit ∈ as, digit < B) (hb : ∀ digit ∈ bs, digit < B) :
    (schoolbookMultiply B as bs).length = as.length + bs.length ∧
    (∀ digit ∈ schoolbookMultiply B as bs, digit < B) ∧
    Nat.ofDigits B (schoolbookMultiply B as bs) = Nat.ofDigits B as * Nat.ofDigits B bs :=
  sorry

theorem schoolbookMultiply_actual_RAM (B : ℕ) (hB : 1 < B) :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ as bs : List ℕ, 0 < as.length → 0 < bs.length →
        (∀ digit ∈ as, digit < B) → (∀ digit ∈ bs, digit < B) →
        ANTLocal.IntRAM.ComputesRawWithin code (arithmeticDigitInput as bs)
          ((as.length + bs.length : ℤ) :: (schoolbookMultiply B as bs).map Int.ofNat)
          ((K : ℝ) * as.length * bs.length) C d :=
  sorry


end

end Ch3

-- Remark 3.7.2: the source's base-`B` digit vectors, digit reads, and value recovery. `Nat.digits`
-- is little-endian (least significant digit first) and `Nat.ofDigits` inverts it on digit vectors.
#check Nat.digits
#check Nat.ofDigits
#check Nat.ofDigits_cons
#check Nat.ofDigits_digits
#check Nat.mul_ofDigits
#check Nat.ofDigits_lt_base_pow_length
#check Nat.size

-- Remark 3.7.2: the source's reduction step `(carry, c_{i+j}) ← QuoRem(tmp, B)` uses the
-- chapter's `Ch3.QuoRem` pair operation.
#check Ch3.QuoRem
#check Ch3.QuoRem_def
#check Ch3.QuoRem_fst
#check Ch3.QuoRem_snd
#check Ch3.QuoRem_spec

-- Remark 3.7.2: the source's inner-loop value `tmp ← a_i * b_j + c_{i+j} + carry` is the loop step
-- value `Ch3.schoolbookMulStep` of `Ch3.Remark_3_7_3_MulStep`.
#check Ch3.schoolbookMulStep
#check Ch3.schoolbookMulStep_def

-- Remark 3.7.2: the concrete schoolbook-multiplication cost data and the labeled estimate. The
-- digit-product count, the column/reduction-step count, the total step count, and the `O (k · ℓ)`
-- estimate are owned by `Ch3.Remark_3_7_2_MulCost`.
#check Ch3.schoolbookMulDigitMultiplications
#check Ch3.schoolbookMulColumns
#check Ch3.schoolbookMulWorkCoefficient
#check Ch3.schoolbookMulStepCount
#check Ch3.schoolbookMulWorkBound
#check Ch3.schoolbookMulDigitMultiplications_eq
#check Ch3.schoolbookMulColumns_eq
#check Ch3.schoolbookMulStepCount_eq
#check Ch3.schoolbookMulStepCount_le_workBound
#check Ch3.schoolbookMulStepCount_isBigO
#check Ch3.schoolbookMulStepCountAt_isBigO
