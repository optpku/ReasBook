/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem

set_option linter.unusedVariables false

/-!
# The carry algorithm on base-`B` digit vectors

Reusable foundation for `Ch3/Exercise_3_5_1.lean` (source Exercise 3.5.1, §3.3.1 Addition).

The source takes the base-`B` digit vectors `a = (a_{k-1}⋯a_0)_B` and `b = (b_{ℓ-1}⋯b_0)_B` of two
unsigned integers with `k ≥ ℓ ≥ 1` and computes the sum `c := a + b = (c_k c_{k-1}⋯c_0)_B` by the
standard paper-and-pencil method: starting from `carry ← 0`, it performs, for `i ← 0` to `ℓ - 1`,
the step `tmp ← aᵢ + bᵢ + carry`, `(carry, cᵢ) ← QuoRem(tmp, B)`, then for `i ← ℓ` to `k - 1` the
step `tmp ← aᵢ + carry`, `(carry, cᵢ) ← QuoRem(tmp, B)`, and finally `c_k ← carry`. In every loop
iteration the value of `carry` is `0` or `1`, and the value of `tmp` lies between `0` and `2B - 1`.

The reusable non-`Prop` data owner is `Ch3.addCarry`, the deterministic little-endian carry
recursion: consuming the low digits while both vectors have digits, it applies the source's
reduction step `(carry, cᵢ) ← QuoRem(aᵢ + bᵢ + carry, B)` and continues with the carry produced, and
once the shorter vector is exhausted it consumes the remaining high digits of `a` one at a time. Its
output is a pair: the result digit vector `c_{k-1}⋯c_0` together with the final carry `c_k : ℤ`,
which the source uses arithmetically (`c_k = 0` or `1`). `Ch3.addDigitCount` is the source's index
count `k` for the canonical digit vectors of `a` and `b`.

The recursion is a plain computable function: it carries no proof obligation and no
`Classical.choice`. Its unfolding companions `addCarry_nil`/`addCarry_cons`/`addCarry_def` expose
the recursion for rewriting, so downstream users never need to unfold the internal accumulator. The
value-level identity with mathlib's addition on `Nat.ofDigits` values, the `carry`/`tmp` ranges, and
the final-carry clauses are the `Prop`-valued companions of the source-facing item
`Ch3/Exercise_3_5_1.lean`.
-/

public section

namespace Ch3

/-- Exercise 3.5.1, the addition core: `addCarry B carry as bs` processes the little-endian base-`B`
digit vectors `as` and `bs` with incoming carry `carry : ℤ`, using the source's reduction step
`(carry, cᵢ) ← QuoRem(aᵢ + bᵢ + carry, B)`, and returns the result digit vector together with the
final carry `c_k`. The recursion consumes the low digits while both vectors are nonempty, then pads
with the remaining high digits of `as`; it is the source's paper-and-pencil addition algorithm
adapted from base-10 to base-`B`. -/
def addCarry (B : ℕ) (carry : ℤ) (as bs : List ℕ) : List ℕ × ℤ :=
  match as, bs with
  | a :: as', b :: bs' =>
      let tmp : ℤ := (a : ℤ) + (b : ℤ) + carry
      let carry' := tmp / (B : ℤ)
      let ci := tmp % (B : ℤ)
      let r := addCarry B carry' as' bs'
      (ci.toNat :: r.1, r.2)
  | a :: as', [] =>
      let tmp : ℤ := (a : ℤ) + carry
      let carry' := tmp / (B : ℤ)
      let ci := tmp % (B : ℤ)
      let r := addCarry B carry' as' []
      (ci.toNat :: r.1, r.2)
  | [], _ => ([], carry)

/-- `addCarry B carry as bs` unfolds to the explicit recursion: the low digits are consumed pairwise
through the step `(carry, cᵢ) ← QuoRem(aᵢ + bᵢ + carry, B)`, the remaining high digits of `as` are
padded with the running carry, and an exhausted `as` returns the result digits built so far together
with the current carry. -/
theorem addCarry_def (B : ℕ) (carry : ℤ) (as bs : List ℕ) :
    addCarry B carry as bs =
      (match as, bs with
       | a :: as', b :: bs' =>
           let tmp : ℤ := (a : ℤ) + (b : ℤ) + carry
           let carry' := tmp / (B : ℤ)
           let ci := tmp % (B : ℤ)
           let r := addCarry B carry' as' bs'
           (ci.toNat :: r.1, r.2)
       | a :: as', [] =>
           let tmp : ℤ := (a : ℤ) + carry
           let carry' := tmp / (B : ℤ)
           let ci := tmp % (B : ℤ)
           let r := addCarry B carry' as' []
           (ci.toNat :: r.1, r.2)
       | [], _ => ([], carry)) :=
  sorry

/-- The base case of `addCarry`: an exhausted low-digit vector `as` contributes no further result
digits and the current carry `carry` is returned as the final carry `c_k`, i.e.
`addCarry B carry [] bs = ([], carry)`. -/
theorem addCarry_nil (B : ℕ) (carry : ℤ) (bs : List ℕ) :
    addCarry B carry [] bs = ([], carry) :=
  sorry

/-- One step of the source's addition at the digit pair `aᵢ, bᵢ`: on
`addCarry B carry (a :: as') (b :: bs')` the step `tmp ← aᵢ + bᵢ + carry` is reduced by
`(carry, cᵢ) ← QuoRem(tmp, B)`, whose components are mathlib's floor quotient `tmp / (B : ℤ)`
(`Int.ediv`) and remainder `tmp % (B : ℤ)` (`Int.emod`). The new digit `cᵢ` is the remainder and the
new carry is the quotient, i.e.
`addCarry B carry (a :: as') (b :: bs')`
`= ((a + b + carry) % B).toNat :: (addCarry B ((a + b + carry) / B) as' bs').1`
together with the final carry `(addCarry B ((a + b + carry) / B) as' bs').2`. -/
theorem addCarry_cons (B : ℕ) (carry : ℤ) (a : ℕ) (as' : List ℕ) (b : ℕ) (bs' : List ℕ) :
    addCarry B carry (a :: as') (b :: bs') =
      ((((a : ℤ) + (b : ℤ) + carry) % (B : ℤ)).toNat ::
          (addCarry B (((a : ℤ) + (b : ℤ) + carry) / (B : ℤ)) as' bs').1,
        (addCarry B (((a : ℤ) + (b : ℤ) + carry) / (B : ℤ)) as' bs').2) :=
  sorry

/-- One step of the source's padding loop, taken when the shorter vector `bs` is already exhausted:
on `addCarry B carry (a :: as') []` the step `tmp ← aᵢ + carry` is reduced by
`(carry, cᵢ) ← QuoRem(tmp, B)`, i.e.
`addCarry B carry (a :: as') []`
`= ((a + carry) % B).toNat :: (addCarry B ((a + carry) / B) as' []).1`
together with the final carry `(addCarry B ((a + carry) / B) as' []).2`. -/
theorem addCarry_cons_nil (B : ℕ) (carry : ℤ) (a : ℕ) (as' : List ℕ) :
    addCarry B carry (a :: as') [] =
      ((((a : ℤ) + carry) % (B : ℤ)).toNat ::
          (addCarry B (((a : ℤ) + carry) / (B : ℤ)) as' []).1,
        (addCarry B (((a : ℤ) + carry) / (B : ℤ)) as' []).2) :=
  sorry

/-- Exercise 3.5.1, index count: `addDigitCount B a b` is the source's digit count `k` of
`a = (a_{k-1}⋯a_0)_B`, the number of base-`B` digits of `a` when `a` has at least as many digits as
`b` (`k ≥ ℓ`). It is the length of the canonical little-endian digit vector `Nat.digits B a`. -/
def addDigitCount (B a b : ℕ) : ℕ :=
  (Nat.digits B a).length

/-- The unfolding companion for `addDigitCount`, exposing the count as the length of the canonical
little-endian base-`B` digit vector `Nat.digits B a`. -/
theorem addDigitCount_def (B a b : ℕ) :
    addDigitCount B a b = (Nat.digits B a).length :=
  sorry

end Ch3

end
