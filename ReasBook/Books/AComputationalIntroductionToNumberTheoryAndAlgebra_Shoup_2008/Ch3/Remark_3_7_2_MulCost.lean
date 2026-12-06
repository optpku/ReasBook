/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Size
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Cost data for the schoolbook ("paper-and-pencil") multiplication of unsigned integers

This module is the reusable foundation for `Ch3/Remark_3_7_2.lean` (source Remark 3.7.2, §3.3.3
Multiplication). The source takes the base-`B` representations `a = (a_{k-1} ⋯ a_0)_B` and
`b = (b_{ℓ-1} ⋯ b_0)_B` of two unsigned integers, with `k ≥ 1` and `ℓ ≥ 1`, and computes the
base-`B` representation `c = a · b = (c_{k+ℓ-1} ⋯ c_0)_B` by the standard "paper-and-pencil"
schoolbook algorithm:

```
for i ← 0 to k + ℓ - 1 do c_i ← 0
for i ← 0 to k - 1 do
  carry ← 0
  for j ← 0 to ℓ - 1 do
    tmp ← a_i * b_j + c_{i+j} + carry
    (carry, c_{i+j}) ← QuoRem(tmp, B)
  c_{i+ℓ} ← carry
```

At every step the value of `carry` lies between `0` and `B - 1`, and the value of `tmp` lies between
`0` and `B ^ 2 - 1`. The remark's conclusion is the running-time estimate "may be computed in time
`O (k · ℓ)`".

The reusable primitive owner is the deterministic `ℕ`-valued cost model of that algorithm. The
outer double loop performs exactly `k * ℓ` inner digit products `a_i * b_j` (one per pair of
indices) and exactly `k * ℓ` reduction steps `(carry, c_{i+j}) ← QuoRem(tmp, B)`; these are the two
single-digit operations the remark counts. `Ch3.schoolbookMulStepCount k ℓ` is the total count of
those operations under the chapter's uniform unit-cost model, `Ch3.schoolbookMulWorkBound k ℓ` is
the explicit right-hand side of the `O (k · ℓ)` estimate, and the companion `=O[atTop]` theorems
are the source's claim read through mathlib's canonical `Asymptotics.IsBigO`.

Everything here is deterministic data or a `Prop`-valued estimate; only the estimate and the
value-unfolding lemmas are deferred. The base-`B` digit vectors themselves are mathlib's
`Nat.digits`/`Nat.ofDigits`, and the reduction step is the chapter's `Ch3.QuoRem`; none of that is
redefined here.
-/

open Filter Asymptotics

namespace Ch3

public section

/-- The number of inner digit products `a_i * b_j` performed by the schoolbook multiplication of
two `k`- and `ℓ`-digit unsigned integers: the double loop `i < k`, `j < ℓ` runs once per pair of
indices, giving `k * ℓ`. This is the numerator of the source's `O (k · ℓ)` estimate. -/
def schoolbookMulDigitMultiplications (k ℓ : ℕ) : ℕ :=
  k * ℓ

/-- The number of reduction/column steps `(carry, c_{i+j}) ← QuoRem(tmp, B)` (equivalently the
number of `carry ← 0` initializations, one per outer iteration) performed by the schoolbook
multiplication of two `k`- and `ℓ`-digit unsigned integers: again `k * ℓ`, since each of the `k`
outer iterations runs `ℓ` inner steps. -/
def schoolbookMulColumns (k ℓ : ℕ) : ℕ :=
  k * ℓ

/-- The number of unit-cost RAM instructions charged per single-digit operation; `1` under the
chapter's uniform model (`Ch3.Int.boundedCost n = n`). This is a named constant, so the cost bound
has a single deterministic constant rather than a hidden `∃ C`. -/
def schoolbookMulWorkCoefficient : ℕ :=
  1

/-- The total number of unit-cost single-digit operations performed by the schoolbook
multiplication of two `k`- and `ℓ`-digit unsigned integers: the coefficient times the digit
products plus the reduction/column steps. With `schoolbookMulWorkCoefficient = 1` this is
`k * ℓ + k * ℓ = 2 * k * ℓ`. -/
def schoolbookMulStepCount (k ℓ : ℕ) : ℕ :=
  schoolbookMulWorkCoefficient * (schoolbookMulDigitMultiplications k ℓ + schoolbookMulColumns k ℓ)

/-- The explicit right-hand side of the source's `O (k · ℓ)` estimate,
`(schoolbookMulWorkCoefficient + 1) * (k * ℓ)`. It carries a single deterministic constant, so the
estimate `schoolbookMulStepCount k ℓ ≤ schoolbookMulWorkBound k ℓ` is a concrete inequality
rather than an existence statement. -/
def schoolbookMulWorkBound (k ℓ : ℕ) : ℕ :=
  (schoolbookMulWorkCoefficient + 1) * (k * ℓ)

/-- Defining equation of the digit-product count: `schoolbookMulDigitMultiplications k ℓ` is the
product `k * ℓ` of the two digit counts. -/
theorem schoolbookMulDigitMultiplications_eq (k ℓ : ℕ) :
    schoolbookMulDigitMultiplications k ℓ = k * ℓ :=
  sorry

/-- Defining equation of the column/reduction-step count: `schoolbookMulColumns k ℓ` is the product
`k * ℓ` of the two digit counts. -/
theorem schoolbookMulColumns_eq (k ℓ : ℕ) :
    schoolbookMulColumns k ℓ = k * ℓ :=
  sorry

/-- Defining equation of the total step count: `schoolbookMulStepCount k ℓ` is the coefficient
`schoolbookMulWorkCoefficient` times the sum of the digit-product and column counts. This is the
projection normal form downstream users rewrite with. -/
theorem schoolbookMulStepCount_eq (k ℓ : ℕ) :
    schoolbookMulStepCount k ℓ =
      schoolbookMulWorkCoefficient *
        (schoolbookMulDigitMultiplications k ℓ + schoolbookMulColumns k ℓ) :=
  sorry

/-- The concrete cost inequality underlying the source's estimate: the total single-digit step
count of the schoolbook multiplication is bounded by the explicit quantity
`schoolbookMulWorkBound k ℓ`. -/
theorem schoolbookMulStepCount_le_workBound (k ℓ : ℕ) :
    schoolbookMulStepCount k ℓ ≤ schoolbookMulWorkBound k ℓ :=
  sorry

/-- Remark 3.7.2: the running time of the schoolbook multiplication of two unsigned integers with
`k` and `ℓ` base-`B` digits is `O (k · ℓ)`. Stated for the deterministic step count
`schoolbookMulStepCount` against the digit-parameter product `k * ℓ`, with both sides cast into `ℤ`
so that mathlib's canonical `Asymptotics.IsBigO` over `ℤ` applies (`ℕ` carries no norm instance). -/
theorem schoolbookMulStepCount_isBigO :
    (fun p : ℕ × ℕ => ((schoolbookMulStepCount p.1 p.2 : ℕ) : ℤ)) =O[atTop]
      (fun p : ℕ × ℕ => ((p.1 * p.2 : ℕ) : ℤ)) :=
  sorry

/-- Remark 3.7.2, one digit-length-at-a-time reading at fixed `ℓ`: for a multiplier with `ℓ` base-`B`
digits and a multiplicand with `k → ∞` digits, the step count is `O k`, the source's `O (k · ℓ)`
with the `ℓ`-factor held constant. -/
theorem schoolbookMulStepCountAt_isBigO (ℓ : ℕ) :
    (fun k : ℕ => ((schoolbookMulStepCount k ℓ : ℕ) : ℤ)) =O[atTop]
      (fun k : ℕ => ((k * ℓ : ℕ) : ℤ)) :=
  sorry

end

end Ch3
