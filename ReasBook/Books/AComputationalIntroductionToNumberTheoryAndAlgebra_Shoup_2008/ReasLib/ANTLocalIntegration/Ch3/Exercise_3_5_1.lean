/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1_AddCarry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

/-!
# Exercise 3.5.1: the paper-and-pencil addition algorithm

The source (§3.3.1 Addition) takes the base-`B` digit vectors `a = (a_{k-1}⋯a_0)_B` and
`b = (b_{ℓ-1}⋯b_0)_B` of two unsigned integers with `k ≥ ℓ ≥ 1` and computes the sum
`c := a + b = (c_k c_{k-1}⋯c_0)_B` by the standard paper-and-pencil method, adapted from base-10 to
base-`B`: start with `carry ← 0`; for `i ← 0` to `ℓ - 1` perform `tmp ← aᵢ + bᵢ + carry`,
`(carry, cᵢ) ← QuoRem(tmp, B)`; for `i ← ℓ` to `k - 1` perform `tmp ← aᵢ + carry`,
`(carry, cᵢ) ← QuoRem(tmp, B)`; and finally `c_k ← carry`. In every loop iteration `carry` is `0`
or `1` and `tmp` lies between `0` and `2B - 1`, and the running time is `O(k)`.

The digit routine is `Ch3.addCarry` (in `Ch3.Exercise_3_5_1_AddCarry`), the little-endian carry
recursion whose reduction step `(carry, cᵢ) ← QuoRem(aᵢ + bᵢ + carry, B)` is the chapter's
`Ch3.QuoRem` on `ℤ`. The base-`B` digit vectors are mathlib's `Nat.digits` and the value they denote
is `Nat.ofDigits`, with the source's digit count `k` named `Ch3.addDigitCount`. The statements below
split the source's clauses into atomic labeled declarations: the value identity
`Nat.ofDigits B c = a + b`, the `carry ∈ {0, 1}` and `0 ≤ tmp ≤ 2B - 1` ranges, the `c_k` top-digit
clause, the digit bound, and the `O(k)` running-time clause.
-/

public section

-- Exercise 3.5.1: the source's base-`B` digit vectors and value recovery.
#check Nat.digits
#check Nat.ofDigits
#check Nat.ofDigits_cons
#check Nat.ofDigits_digits
#check Nat.digits_lt_base

-- Exercise 3.5.1: the value-level addition law for equal-length digit vectors and the high-digit
-- bound `c_k` / digit-range side of the algorithm.
#check Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq
#check Nat.ofDigits_lt_base_pow_length

-- Exercise 3.5.1: the carry recursion and digit count of the foundation module.
#check Ch3.addCarry
#check Ch3.addCarry_def
#check Ch3.addCarry_nil
#check Ch3.addCarry_cons
#check Ch3.addCarry_cons_nil
#check Ch3.addDigitCount

-- Exercise 3.5.1: the source's reduction step `(carry, cᵢ) ← QuoRem(tmp, B)` is the chapter's
-- `Ch3.QuoRem` pair operation on `ℤ`, whose components are the floor quotient and remainder.
#check Ch3.QuoRem
#check Ch3.QuoRem_def
#check Ch3.QuoRem_fst
#check Ch3.QuoRem_snd
#check Ch3.QuoRem_spec

namespace Ch3

/-- Exercise 3.5.1 (1): for the base-`B` digit vectors `a = (a_{k-1}⋯a_0)_B` and
`b = (b_{ℓ-1}⋯b_0)_B` of two unsigned integers with `k ≥ ℓ ≥ 1`, the carry algorithm starting from
carry `0` produces result digits `c` together with the final carry `c_k`, and the `k + 1`-digit
vector `c ++ [c_k]` denotes the sum: `Nat.ofDigits B (c ++ [c_k]) = a + b`, the value-level unsigned
sum. This is the source's `c := a + b = (c_k c_{k-1}⋯c_0)_B` computed by the paper-and-pencil
method, with `k = (Nat.digits B a).length ≥ ℓ = (Nat.digits B b).length`. -/
theorem exercise_3_5_1_value_spec
    (B : ℕ) (hB : 1 < B) (a b : ℕ) (ha : (Nat.digits B a).length ≠ 0)
    (hb : (Nat.digits B b).length ≠ 0)
    (hlen : (Nat.digits B b).length ≤ (Nat.digits B a).length) :
    Nat.ofDigits B ((addCarry B 0 (Nat.digits B a) (Nat.digits B b)).1 ++
          [(addCarry B 0 (Nat.digits B a) (Nat.digits B b)).2.toNat]) = a + b :=
  sorry

/-- Exercise 3.5.1 (2): at each of the source's digit steps `tmp ← aᵢ + bᵢ + carry`,
`tmp ← aᵢ + carry`, the running carry `carry` is `0` or `1`. Since the new carry is the floor
quotient `tmp / (B : ℤ)` of the step value `tmp`, this is exactly `tmp / (B : ℤ) ∈ {0, 1}` for
digits `aᵢ, bᵢ < B` and an incoming carry `carry ∈ {0, 1}`. -/
theorem exercise_3_5_1_carry_range
    (B : ℕ) (hB : 1 < B) (carry : ℤ) (hcarry : carry = 0 ∨ carry = 1)
    (a b : ℕ) (hab : a < B) (hbb : b < B) :
    ((a : ℤ) + (b : ℤ) + carry) / (B : ℤ) = 0 ∨
        ((a : ℤ) + (b : ℤ) + carry) / (B : ℤ) = 1 :=
  sorry

/-- Exercise 3.5.1 (3): at each of the source's digit steps `tmp ← aᵢ + bᵢ + carry`,
`tmp ← aᵢ + carry`, the step value `tmp` lies between `0` and `2B - 1`. For digits `aᵢ, bᵢ < B` and
an incoming carry `carry ∈ {0, 1}` this is `0 ≤ aᵢ + bᵢ + carry ≤ 2B - 1`. -/
theorem exercise_3_5_1_tmp_bound
    (B : ℕ) (hB : 1 < B) (carry : ℤ) (hcarry : carry = 0 ∨ carry = 1)
    (a b : ℕ) (hab : a < B) (hbb : b < B) :
    0 ≤ (a : ℤ) + (b : ℤ) + carry ∧ (a : ℤ) + (b : ℤ) + carry ≤ 2 * (B : ℤ) - 1 :=
  sorry

/-- Exercise 3.5.1 (4): the source's final carry `c_k ← carry`, with `c = (c_k c_{k-1}⋯c_0)_B` the
`k + 1`-digit representation of the sum. Writing the result digit vector as `c = (addCarry …).1`
and the top digit as `c_k = (addCarry …).2`, the `k + 1`-digit vector `c ++ [c_k]` denotes the sum,
i.e. `Nat.ofDigits B (c ++ [c_k]) = a + b`; the leading-digit decomposition
`a + b = B ^ k * c_k + Nat.ofDigits B c` reads off `c_k`, and the source's `k ≥ ℓ ≥ 1` is
`(Nat.digits B b).length ≤ (Nat.digits B a).length`. The top digit `c_k` is `0` or `1`. -/
theorem exercise_3_5_1_final_carry
    (B : ℕ) (hB : 1 < B) (a b : ℕ)
    (hlen : (Nat.digits B b).length ≤ (Nat.digits B a).length) :
    Nat.ofDigits B ((addCarry B 0 (Nat.digits B a) (Nat.digits B b)).1 ++
          [(addCarry B 0 (Nat.digits B a) (Nat.digits B b)).2.toNat]) = a + b ∧
      ((addCarry B 0 (Nat.digits B a) (Nat.digits B b)).2 = 0 ∨
        (addCarry B 0 (Nat.digits B a) (Nat.digits B b)).2 = 1) :=
  sorry

/-- Exercise 3.5.1 (5): the sum fits in `k + 1` base-`B` digits, so
`c = (c_k c_{k-1}⋯c_0)_B` is a well-formed representation of `a + b`. Under the source's
`k ≥ ℓ ≥ 1` the longer digit count `k` is `Ch3.addDigitCount B a b = (Nat.digits B a).length`, and
the clause reads `a + b < B ^ (k + 1)`. -/
theorem exercise_3_5_1_digit_bound
    (B : ℕ) (hB : 1 < B) (a b : ℕ) (ha : (Nat.digits B a).length ≠ 0)
    (hb : (Nat.digits B b).length ≠ 0)
    (hlen : (Nat.digits B b).length ≤ (Nat.digits B a).length) :
    Nat.ofDigits B (Nat.digits B a) + Nat.ofDigits B (Nat.digits B b) <
      B ^ (addDigitCount B a b + 1) :=
  sorry

/-- Exercise 3.5.1 (6): the paper-and-pencil method computes the base-`B` representation of `a + b`
in time `O(k)`. Under the source's `k ≥ ℓ ≥ 1` the digit count `k := Ch3.addDigitCount B a b` is
the longer input's length `(Nat.digits B a).length`, and the routine performs `k + 1` carry steps
(one per digit of the longer input, plus the final `c_k ← carry`) at unit cost each. With the
source's non-degeneracy assumption `k ≥ 1` the step count `addDigitCount B a b + 1` is bounded by
`C * addDigitCount B a b` for the constant `C = 2`. -/
theorem exercise_3_5_1_cost_linear
    (B : ℕ) (hB : 1 < B) (a b : ℕ) (ha : (Nat.digits B a).length ≠ 0)
    (hb : (Nat.digits B b).length ≠ 0)
    (hlen : (Nat.digits B b).length ≤ (Nat.digits B a).length) :
    ∃ C : ℕ, 0 < C ∧ addDigitCount B a b + 1 ≤ C * addDigitCount B a b :=
  sorry


/-- The two padded little-endian input vectors, preceded by their lengths. -/
def arithmeticDigitInput (as bs : List ℕ) : List ℤ :=
  [(as.length : ℤ), (bs.length : ℤ)] ++ as.map Int.ofNat ++ bs.map Int.ofNat

/-- The carry routine emits k lower digits and the final carry as digit k. -/
def addCarryOutput (B : ℕ) (as bs : List ℕ) : List ℕ :=
  let result := addCarry B 0 as bs
  result.1 ++ [result.2.toNat]

theorem addCarryOutput_spec (B : ℕ) (hB : 1 < B) (as bs : List ℕ)
    (hb : 0 < bs.length) (hlen : bs.length ≤ as.length)
    (ha : ∀ digit ∈ as, digit < B) (hbs : ∀ digit ∈ bs, digit < B) :
    (addCarryOutput B as bs).length = as.length + 1 ∧
    (∀ digit ∈ addCarryOutput B as bs, digit < B) ∧
    Nat.ofDigits B (addCarryOutput B as bs) = Nat.ofDigits B as + Nat.ofDigits B bs :=
  sorry

/-- The linear running time is uniform over all valid digit arrays at this fixed base. -/
theorem addCarry_actual_RAM_linear (B : ℕ) (hB : 1 < B) :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ as bs : List ℕ, 0 < bs.length → bs.length ≤ as.length →
        (∀ digit ∈ as, digit < B) → (∀ digit ∈ bs, digit < B) →
        ANTLocal.IntRAM.ComputesRawWithin code (arithmeticDigitInput as bs)
          ((as.length + 1 : ℤ) :: (addCarryOutput B as bs).map Int.ofNat)
          ((K : ℝ) * as.length) C d :=
  sorry


end Ch3

end
