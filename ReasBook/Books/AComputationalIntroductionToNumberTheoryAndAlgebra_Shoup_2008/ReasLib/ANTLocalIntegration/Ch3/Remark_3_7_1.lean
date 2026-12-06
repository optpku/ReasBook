/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_2_MulCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_3_MulStep
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Remark 3.7.1: the product of a `k`-digit and an `ℓ`-digit unsigned integer

The source (§3.3.3 Multiplication) takes unsigned integers
`a = (a_{k-1} ⋯ a_0)_B` and `b = (b_{ℓ-1} ⋯ b_0)_B` with `k ≥ 1` and `ℓ ≥ 1`, and states
that `c := a · b` is of the form `(c_{k+ℓ-1} ⋯ c_0)_B`, that it may be computed in time
`O (k · ℓ)` by the displayed schoolbook loop, and that the loop body keeps `carry` and `tmp`
in range.

The product-form clause is recorded by two atomic theorems in `Nat`, over digit
lists `as`, `bs : List ℕ` for `a = Nat.ofDigits B as` and `b = Nat.ofDigits B bs`:

- `Nat.ofDigits_mul_lt_base_pow_length_add_length`: the product satisfies the strict bound
  `Nat.ofDigits B as * Nat.ofDigits B bs < B ^ (as.length + bs.length)`, combining
  `Nat.mul_ofDigits` with `Nat.ofDigits_lt_base_pow_length` for the digitwise-scaled list
  `bs.map (Nat.ofDigits B as * ·)`; this is the formal reading of the `k + ℓ`-place
  accumulation, and since the top digit `c_{k+ℓ-1}` may vanish it must not be stated as an
  exact place count;
- `Nat.digits_mul_length_le_add_length`: consequently
  `(B.digits (Nat.ofDigits B as * Nat.ofDigits B bs)).length ≤ as.length + bs.length`, via
  `Nat.digits_length_le_iff`; the round trip to digit vectors is `Nat.ofDigits_digits`.

The labeled source-facing entries `Ch3.ofDigits_mul_lt_base_pow_length_add_length` (1) and
`Ch3.ofDigits_mul_digits_length_le_add_length` (2) are thin bridges to these `Nat` owners.

The `O (k · ℓ)` timing clause, whose step count covers the `k · ℓ` inner digit products and
reduction steps, is owned by `Ch3.schoolbookMulStepCount`,
`Ch3.schoolbookMulWorkBound`, `Ch3.schoolbookMulStepCount_le_workBound`,
`Ch3.schoolbookMulStepCount_isBigO` and `Ch3.schoolbookMulStepCountAt_isBigO` in
`Ch3.Remark_3_7_2_MulCost` (the `k + ℓ` digit initialization is a lower-order `O (k + ℓ)`
overhead not included in `Ch3.schoolbookMulStepCount`). The loop body range note is owned by
`Ch3.schoolbookMulStep_carry_range` and `Ch3.schoolbookMulStep_tmp_range` in
`Ch3.Remark_3_7_3_MulStep`. Those canonical owners are recorded in the `#check` block below.
-/

public section

namespace Nat

/-- The product of the base-`B` digit vectors `as` and `bs`, read as
`Nat.ofDigits B as` and `Nat.ofDigits B bs`, is strictly smaller than `B ^ (k + ℓ)` with
`k = as.length` and `ℓ = bs.length`, so it fits into `k + ℓ` base-`B` places. -/
theorem ofDigits_mul_lt_base_pow_length_add_length {B : ℕ} {as bs : List ℕ}
    (hB : 1 < B) (has : ∀ x ∈ as, x < B) (hbs : ∀ x ∈ bs, x < B) :
    Nat.ofDigits B as * Nat.ofDigits B bs < B ^ (as.length + bs.length) := sorry

/-- The normalized base-`B` expansion `(B.digits (Nat.ofDigits B as * Nat.ofDigits B bs))`
of the product of two base-`B` digit vectors occupies at most `as.length + bs.length`
places. The leading coefficient may vanish, so this is an upper bound. -/
theorem digits_mul_length_le_add_length {B : ℕ} {as bs : List ℕ}
    (hB : 1 < B) (has : ∀ x ∈ as, x < B) (hbs : ∀ x ∈ bs, x < B) :
    (B.digits (Nat.ofDigits B as * Nat.ofDigits B bs)).length ≤ as.length + bs.length :=
  sorry

end Nat

namespace Ch3

/-- Remark 3.7.1 (1): the product `a · b` of the base-`B` digit vectors
`a = Nat.ofDigits B as` and `b = Nat.ofDigits B bs` is smaller than `B ^ (k + ℓ)` with
`k = as.length` and `ℓ = bs.length`, so `c` fits into `k + ℓ` base-`B` places. The source
assumes `k ≥ 1` and `ℓ ≥ 1`; these are not needed and are not assumed here. -/
theorem ofDigits_mul_lt_base_pow_length_add_length {B : ℕ} {as bs : List ℕ}
    (hB : 1 < B) (has : ∀ x ∈ as, x < B) (hbs : ∀ x ∈ bs, x < B) :
    Nat.ofDigits B as * Nat.ofDigits B bs < B ^ (as.length + bs.length) :=
  Nat.ofDigits_mul_lt_base_pow_length_add_length hB has hbs

/-- Remark 3.7.1 (2): the base-`B` representation of the product
`Nat.ofDigits B as * Nat.ofDigits B bs` occupies at most `as.length + bs.length` places,
i.e. `c = (c_{k+ℓ-1} ⋯ c_0)_B` with `k = as.length`, `ℓ = bs.length`; the top digit may be
zero, so this is an upper bound on the place count. The source assumes `k ≥ 1` and
`ℓ ≥ 1`; these are not needed and are not assumed here. -/
theorem ofDigits_mul_digits_length_le_add_length {B : ℕ} {as bs : List ℕ}
    (hB : 1 < B) (has : ∀ x ∈ as, x < B) (hbs : ∀ x ∈ bs, x < B) :
    (B.digits (Nat.ofDigits B as * Nat.ofDigits B bs)).length ≤ as.length + bs.length :=
  Nat.digits_mul_length_le_add_length hB has hbs

end Ch3

#check Nat.ofDigits_lt_base_pow_length
#check Nat.mul_ofDigits
#check Nat.ofDigits_digits
#check Nat.digits_length_le_iff

#check Ch3.schoolbookMulStepCount
#check Ch3.schoolbookMulWorkBound
#check Ch3.schoolbookMulStepCount_le_workBound
#check Ch3.schoolbookMulStepCount_isBigO
#check Ch3.schoolbookMulStepCountAt_isBigO
#check Ch3.schoolbookMulStep_carry_range
#check Ch3.schoolbookMulStep_tmp_range

end

#check @Ch3.schoolbookMultiply_spec
#check @Ch3.schoolbookMultiply_actual_RAM
