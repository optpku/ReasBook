/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas

set_option linter.unusedVariables false

/-!
# The borrow-carry subtraction algorithm on base-`B` digit vectors

Reusable foundation for `Ch3/Exercise_3_6_1.lean` (source Exercise 3.6.1, §3.3.2 Subtraction).

The source takes the base-`B` digit vectors `a = (a_{k-1}⋯a_0)_B` and `b = (b_{ℓ-1}⋯b_0)_B` of two
unsigned integers with `k ≥ ℓ ≥ 1` and computes the difference `c := a - b` by the same
paper-and-pencil carry algorithm as addition, with the digit expression `a_i + b_i` replaced by
`a_i - b_i`. In every loop iteration the value of `carry` is `0` or `-1`, and the value of `tmp`
lies between `-B` and `B - 1`; the final carry `c_k` is `0` exactly when `a ≥ b` and is `-1`
otherwise.

The reusable non-`Prop` data owner is `Ch3.borrowSub`, the deterministic little-endian borrow-carry
recursion: consuming the low digits while both vectors have digits, it applies the source's
reduction step `(carry, cᵢ) ← QuoRem(aᵢ - bᵢ + carry, B)` and continues with the borrow produced,
and once the shorter vector is exhausted it consumes the remaining high digits of `a` one at a
time. Its output is a pair: the result digit vector `c_{k-1}⋯c_0` together with the final borrow
`c_k : ℤ`, which the source uses arithmetically (`c_k = 0` or `-1`).`Ch3.subDigitCount` is the
source's index count `k` for the canonical digit vectors of `a` and `b`.

The recursion is a plain computable function: it carries no proof obligation and no
`Classical.choice`. Its unfolding companions `borrowSub_nil`/`borrowSub_cons`/`borrowSub_def`
expose the recursion for rewriting, so downstream users never need to unfold the internal
accumulator. The value-level identity with mathlib's subtraction on `Nat.ofDigits` values, the
`carry`/`tmp` ranges, and the sign/complement clauses are the `Prop`-valued companions of the
source-facing item `Ch3/Exercise_3_6_1.lean`.
-/

public section

namespace Ch3

/-- Exercise 3.6.1, the subtraction core: `borrowSub B borrow as bs` processes the little-endian
base-`B` digit vectors `as` and `bs` with incoming borrow `borrow : ℤ`, using the source's reduction
step `(carry, cᵢ) ← QuoRem(aᵢ - bᵢ + carry, B)`, and returns the result digit vector together with
the final borrow `c_k`. The recursion consumes the low digits while both vectors are nonempty, then
pads with the remaining high digits of `as`; it is the same carry algorithm as the source's addition
with `aᵢ + bᵢ` replaced by `aᵢ - bᵢ`. -/
def borrowSub (B : ℕ) (borrow : ℤ) (as bs : List ℕ) : List ℕ × ℤ :=
  match as, bs with
  | a :: as', b :: bs' =>
      let tmp : ℤ := (a : ℤ) - (b : ℤ) + borrow
      let carry := tmp / (B : ℤ)
      let ci := tmp % (B : ℤ)
      let r := borrowSub B carry as' bs'
      (ci.toNat :: r.1, r.2)
  | a :: as', [] =>
      let tmp : ℤ := (a : ℤ) + borrow
      let carry := tmp / (B : ℤ)
      let ci := tmp % (B : ℤ)
      let r := borrowSub B carry as' []
      (ci.toNat :: r.1, r.2)
  | [], _ => ([], borrow)

/-- `borrowSub B borrow as bs` unfolds to the explicit recursion: the low digits are consumed
pairwise through the step `(carry, cᵢ) ← QuoRem(aᵢ - bᵢ + carry, B)`, the remaining high digits of
`as` are padded with the running borrow, and an exhausted `as` returns the result digits built so
far together with the current borrow. -/
theorem borrowSub_def (B : ℕ) (borrow : ℤ) (as bs : List ℕ) :
    borrowSub B borrow as bs =
      (match as, bs with
       | a :: as', b :: bs' =>
           let tmp : ℤ := (a : ℤ) - (b : ℤ) + borrow
           let carry := tmp / (B : ℤ)
           let ci := tmp % (B : ℤ)
           let r := borrowSub B carry as' bs'
           (ci.toNat :: r.1, r.2)
       | a :: as', [] =>
           let tmp : ℤ := (a : ℤ) + borrow
           let carry := tmp / (B : ℤ)
           let ci := tmp % (B : ℤ)
           let r := borrowSub B carry as' []
           (ci.toNat :: r.1, r.2)
       | [], _ => ([], borrow)) :=
  sorry

/-- The base case of `borrowSub`: an exhausted low-digit vector `as` contributes no further result
digits and the current borrow `borrow` is returned as the final borrow `c_k`, i.e.
`borrowSub B borrow [] bs = ([], borrow)`. -/
theorem borrowSub_nil (B : ℕ) (borrow : ℤ) (bs : List ℕ) :
    borrowSub B borrow [] bs = ([], borrow) :=
  sorry

/-- One step of the source's subtraction at the digit pair `aᵢ, bᵢ`: on
`borrowSub B borrow (a :: as') (b :: bs')` the step `tmp ← aᵢ - bᵢ + carry` is reduced by
`(carry, cᵢ) ← QuoRem(tmp, B)`, whose components are mathlib's floor quotient `tmp / (B : ℤ)`
(`Int.ediv`) and remainder `tmp % (B : ℤ)` (`Int.emod`). The new digit `cᵢ` is the remainder and
the new borrow is the quotient, i.e.
`borrowSub B borrow (a :: as') (b :: bs')`
`= ((a - b + borrow) % B).toNat :: (borrowSub B ((a - b + borrow) / B) as' bs').1`
together with the final borrow `(borrowSub B ((a - b + borrow) / B) as' bs').2`. -/
theorem borrowSub_cons (B : ℕ) (borrow : ℤ) (a : ℕ) (as' : List ℕ) (b : ℕ) (bs' : List ℕ) :
    borrowSub B borrow (a :: as') (b :: bs') =
      ((((a : ℤ) - (b : ℤ) + borrow) % (B : ℤ)).toNat ::
          (borrowSub B (((a : ℤ) - (b : ℤ) + borrow) / (B : ℤ)) as' bs').1,
        (borrowSub B (((a : ℤ) - (b : ℤ) + borrow) / (B : ℤ)) as' bs').2) :=
  sorry

/-- Exercise 3.6.1, index count: `subDigitCount B a b` is the source's digit count `k` of
`a = (a_{k-1}⋯a_0)_B`, the number of base-`B` digits of `a` when `a` has at least as many digits as
`b` (`k ≥ ℓ`). It is the length of the canonical little-endian digit vector `Nat.digits B a`. -/
def subDigitCount (B a b : ℕ) : ℕ :=
  (Nat.digits B a).length

/-- The unfolding companion for `subDigitCount`, exposing the count as the length of the canonical
little-endian base-`B` digit vector `Nat.digits B a`. -/
theorem subDigitCount_def (B a b : ℕ) :
    subDigitCount B a b = (Nat.digits B a).length :=
  sorry

end Ch3

end
