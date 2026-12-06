/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem

/-!
# Remark 3.5.1: the per-iteration range invariants of paper-and-pencil addition

Source §3.3.1 "Addition", Remark 3.5.1, immediately after Algorithm 3.5.1. The base-`B`
paper-and-pencil addition of the digit vectors `a = (a_{k-1}⋯a_0)_B` and `b = (b_{ℓ-1}⋯b_0)_B`
runs the steps `tmp ← aᵢ + bᵢ + carry`, `tmp ← aᵢ + carry`, `(carry, cᵢ) ← QuoRem(tmp, B)` and
finally `c_k ← carry`. The remark notes that in every loop iteration the running `carry` is `0` or
`1`, and the step value `tmp` lies between `0` and `2B - 1`.

Both clauses are invariants about the per-step data `aᵢ, bᵢ < B` and `carry ∈ {0, 1}`: the new
carry is the `ℤ`-division quotient `tmp / (B : ℤ)` of the step value (equal to the floor since
`0 ≤ tmp`), so the first clause is
`tmp / (B : ℤ) ∈ {0, 1}` and the second is `0 ≤ tmp ∧ tmp ≤ 2B - 1`. These are exactly the two
atomic `Prop`-valued facts already owned by the sibling item `Ch3/Exercise_3_5_1.lean` for the
pairwise step, so those owners are canonical-reuse checks below rather than restatements. The
high-digit step `tmp ← aᵢ + carry` is not covered by those owners and is stated by the two thin
bridge theorems `remark_3_5_1_high_step_carry_range` and `remark_3_5_1_high_step_tmp_range`.
-/

-- Remark 3.5.1: the per-step values of the paper-and-pencil addition. The step value `tmp` is
-- `aᵢ + bᵢ + carry`, its carry component is the `ℤ`-division quotient realized by `Ch3.QuoRem` on
-- `ℤ`, and the digit-range hypothesis `aᵢ, bᵢ < B` feeding both invariants is `Nat.digits_lt_base`.
#check Nat.digits
#check Nat.digits_lt_base
#check Ch3.QuoRem
#check Ch3.QuoRem_fst
#check Ch3.addCarry
#check Ch3.addCarry_cons
#check Ch3.addCarry_cons_nil

-- Remark 3.5.1: the pair-step range invariants are already owned by the sibling item
-- `Ch3/Exercise_3_5_1.lean`, so the remark surfaces those owners directly instead of
-- restating them.
#check Ch3.exercise_3_5_1_carry_range
#check Ch3.exercise_3_5_1_tmp_bound

public section

namespace Ch3

/-- High-digit step carry range: for an incoming carry `carry ∈ {0, 1}` and high digit `aᵢ < B`
(`1 < B`), the step `tmp ← aᵢ + carry` of the padding recursion has carry component
`tmp / (B : ℤ)`, which is `0` or `1`. -/
theorem remark_3_5_1_high_step_carry_range
    (B : ℕ) (hB : 1 < B) (carry : ℤ) (hcarry : carry = 0 ∨ carry = 1) (a : ℕ) (ha : a < B) :
    ((a : ℤ) + carry) / (B : ℤ) = 0 ∨ ((a : ℤ) + carry) / (B : ℤ) = 1 :=
  sorry

/-- High-digit step value range: for `carry ∈ {0, 1}` and `aᵢ < B` (`1 < B`), the step value
`tmp = aᵢ + carry` of the padding recursion satisfies `0 ≤ tmp ≤ 2B - 1`. -/
theorem remark_3_5_1_high_step_tmp_range
    (B : ℕ) (hB : 1 < B) (carry : ℤ) (hcarry : carry = 0 ∨ carry = 1) (a : ℕ) (ha : a < B) :
    0 ≤ (a : ℤ) + carry ∧ (a : ℤ) + carry ≤ 2 * (B : ℤ) - 1 :=
  sorry

end Ch3

end
