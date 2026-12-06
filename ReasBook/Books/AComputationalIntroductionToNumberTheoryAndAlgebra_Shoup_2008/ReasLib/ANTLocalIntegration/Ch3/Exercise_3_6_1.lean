/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_6_1_BorrowSub
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem

/-!
# Exercise 3.6.1: the borrow-carry subtraction algorithm

The source (§3.3.2 Subtraction) takes the base-`B` digit vectors `a = (a_{k-1}⋯a_0)_B` and
`b = (b_{ℓ-1}⋯b_0)_B` of two unsigned integers with `k ≥ ℓ ≥ 1` and computes the difference
`c := a - b` by the same algorithm as addition, with the expression `a_i + b_i` replaced by
`a_i - b_i`. In every loop iteration the value of `carry` is `0` or `-1`, and the value of `tmp`
lies between `-B` and `B - 1`. If `a ≥ b` then `c_k = 0` (there is no carry out of the last loop
iteration); otherwise `c_k = -1` and `b - a = B^k - (c_{k-1}⋯c_0)_B`, which can be computed with
another execution of the subtraction routine.

The digit routine is `Ch3.borrowSub` (in `Ch3.Exercise_3_6_1_BorrowSub`), the little-endian
borrow-carry recursion whose reduction step `(carry, cᵢ) ← QuoRem(aᵢ - bᵢ + carry, B)` is the
chapter's `Ch3.QuoRem` on `ℤ`. The base-`B` digit vectors are mathlib's `Nat.digits` and the value
they denote is `Nat.ofDigits`, with the source's digit count `k` named `Ch3.subDigitCount`. The
statements below split the source's clauses into atomic labeled declarations: the value identity
`Nat.ofDigits B c = a - b`, the `carry`/`tmp` ranges, the `c_k` sign dichotomy, and the complement
identity.
-/

public section

-- Exercise 3.6.1: the source's base-`B` digit vectors, value recovery, and digit count.
#check Nat.digits
#check Nat.ofDigits
#check Nat.ofDigits_cons
#check Nat.ofDigits_digits
#check Ch3.borrowSub
#check Ch3.borrowSub_def
#check Ch3.borrowSub_nil
#check Ch3.borrowSub_cons
#check Ch3.subDigitCount

-- Exercise 3.6.1: the source's reduction step `(carry, cᵢ) ← QuoRem(tmp, B)` is the chapter's
-- `Ch3.QuoRem` pair operation on `ℤ`, whose components are the floor quotient and remainder.
#check Ch3.QuoRem
#check Ch3.QuoRem_def
#check Ch3.QuoRem_fst
#check Ch3.QuoRem_snd
#check Ch3.QuoRem_spec

namespace Ch3

/-- Exercise 3.6.1 (1): for the base-`B` digit vectors `a = (a_{k-1}⋯a_0)_B` and
`b = (b_{ℓ-1}⋯b_0)_B` of two unsigned integers with `a ≥ b`, the borrow-carry subtraction starting
from borrow `0` produces result digits `c` with `Nat.ofDigits B c = a - b`, the value-level
unsigned difference. This is the source's `c := a - b` computed by the subtraction routine. -/
theorem exercise_3_6_1_sub_spec
    (B : ℕ) (hB : 1 < B) (a b : ℕ) (ha : (Nat.digits B a).length ≠ 0)
    (hb : (Nat.digits B b).length ≠ 0)
    (hlen : (Nat.digits B b).length ≤ (Nat.digits B a).length) (hle : b ≤ a) :
    Nat.ofDigits B (borrowSub B 0 (Nat.digits B a) (Nat.digits B b)).1 = a - b :=
  sorry

/-- Exercise 3.6.1 (2): at the source's digit step `tmp ← aᵢ - bᵢ + carry`, the running borrow
`carry` is `0` or `-1` and the step value `tmp` lies between `-B` and `B - 1`. Since the new borrow
is the floor quotient `tmp / (B : ℤ)` and the new digit is the remainder `tmp % (B : ℤ)`, the range
condition is exactly `carry ∈ {0, -1}` together with `-B ≤ tmp ≤ B - 1`. -/
theorem exercise_3_6_1_borrow_carry_range
    (B : ℕ) (hB : 1 < B) (borrow : ℤ) (hcarry : borrow = 0 ∨ borrow = -1) :
    ∀ a b : ℕ, a < B → b < B →
      (((a : ℤ) - (b : ℤ) + borrow) / (B : ℤ) = 0 ∨
          ((a : ℤ) - (b : ℤ) + borrow) / (B : ℤ) = -1) ∧
        (-(B : ℤ) ≤ (a : ℤ) - (b : ℤ) + borrow ∧
          (a : ℤ) - (b : ℤ) + borrow ≤ (B : ℤ) - 1) :=
  sorry

/-- Exercise 3.6.1 (3): the sign dichotomy of the final borrow `c_k`. The source's `c_k = 0`
"there is no carry out of the last loop iteration" holds exactly when `a ≥ b`, and otherwise
`c_k = -1`; in both cases `c_k ∈ {0, -1}`. -/
theorem exercise_3_6_1_sign_of_ge
    (B : ℕ) (hB : 1 < B) (a b : ℕ) (ha : (Nat.digits B a).length ≠ 0)
    (hb : (Nat.digits B b).length ≠ 0)
    (hlen : (Nat.digits B b).length ≤ (Nat.digits B a).length) :
    (b ≤ a →
      (borrowSub B 0 (Nat.digits B a) (Nat.digits B b)).2 = 0 ∧
        ((borrowSub B 0 (Nat.digits B a) (Nat.digits B b)).2 = 0 ∨
          (borrowSub B 0 (Nat.digits B a) (Nat.digits B b)).2 = -1)) ∧
      (a < b →
        (borrowSub B 0 (Nat.digits B a) (Nat.digits B b)).2 = -1) :=
  sorry

/-- Exercise 3.6.1 (4): when `a < b` the final borrow is `c_k = -1` and
`b - a = B^k - (c_{k-1}⋯c_0)_B`, the source's complement identity, where `k` is the digit count
`Ch3.subDigitCount B a b` of `a` and `(c_{k-1}⋯c_0)_B` is the value of the result digits. -/
theorem exercise_3_6_1_complement_of_lt
    (B : ℕ) (hB : 1 < B) (a b : ℕ) (ha : (Nat.digits B a).length ≠ 0)
    (hb : (Nat.digits B b).length ≠ 0)
    (hlen : (Nat.digits B b).length ≤ (Nat.digits B a).length) (hlt : a < b) :
    (borrowSub B 0 (Nat.digits B a) (Nat.digits B b)).2 = -1 ∧
      b - a = B ^ subDigitCount B a b -
        Nat.ofDigits B (borrowSub B 0 (Nat.digits B a) (Nat.digits B b)).1 :=
  sorry


/-- The borrow-out selects a second subtraction from the digit vector of B^k. -/
def subtractDigitArrays (B : ℕ) (as bs : List ℕ) : Bool × List ℕ :=
  let result := borrowSub B 0 as bs
  if result.2 < 0 then
    let high := List.replicate as.length 0 ++ [1]
    let magnitude := (borrowSub B 0 high result.1).1.take as.length
    (true, magnitude)
  else (false, result.1)

theorem subtractDigitArrays_spec (B : ℕ) (hB : 1 < B) (as bs : List ℕ)
    (hb : 0 < bs.length) (hlen : bs.length ≤ as.length)
    (ha : ∀ digit ∈ as, digit < B) (hbs : ∀ digit ∈ bs, digit < B) :
    let result := subtractDigitArrays B as bs
    (result.1 = true ↔ Nat.ofDigits B as < Nat.ofDigits B bs) ∧
    (∀ digit ∈ result.2, digit < B) ∧
    (if result.1 then -(Nat.ofDigits B result.2 : ℤ) else (Nat.ofDigits B result.2 : ℤ)) =
      (Nat.ofDigits B as : ℤ) - (Nat.ofDigits B bs : ℤ) :=
  sorry


end Ch3

end
