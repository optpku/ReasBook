/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem

set_option linter.unusedVariables false

/-!
# The multiply-subtract inner loop of the Division with Remainder Algorithm (Fig. 3.1, lines 6–10)

Reusable foundation for `Ch3/Exercise_3_7_5.lean` (source Exercise 3.7.5, §3.3.4 Division with
remainder). The source's normalized Division with Remainder Algorithm (Fig. 3.1) subtracts the
multiple `qᵢ · b` of the divisor from the running remainder block. With the divisor's base-`B`
digits
`b 0, …, b (ℓ-1)`, the running remainder digits `rᵢ, …, r_{i+ℓ}` and the estimated quotient
 digit `qᵢ` (which is `0 ≤ qᵢ ≤ B - 1` after the reduction of line 5), lines 6–10 compute

`(r_{i+ℓ} ⋯ rᵢ)_B ← (r_{i+ℓ} ⋯ rᵢ)_B - qᵢ b`

by the same pencil-and-paper borrow algorithm as §3.3.2, with the digit expression
`tmp ← r_{i+j} - qᵢ b_j + carry` reduced by `(carry, r_{i+j}) ← QuoRem(tmp, B)` and a final carry
added into `r_{i+ℓ}`. The source records that in each loop iteration the value of `tmp` lies between
`-(B^2 - B)` and `B - 1`, and the value of `carry` lies between `-(B - 1)` and `0`.

The reusable non-`Prop` data owner is `Ch3.mulSub`, the deterministic little-endian
multiply-subtract recursion: pairing the running digits `rs` with the divisor digits `bs`, it
applies
the source's reduction step `(carry, rᵢ) ← QuoRem(rᵢ - q * bᵢ + carry, B)` and continues with the
borrow produced, and once the divisor is exhausted it propagates the remaining borrow into the high
digits of `rs`. Its output is a pair: the result digit vector together with the final borrow `carry`
that line 10 adds into `r_{i+ℓ}`. The recursion is a plain computable function carrying no proof
obligation, mirroring `Ch3.borrowSub` of `Ch3/Exercise_3_6_1_BorrowSub.lean`.

`Ch3.mulSubStep` is the single-digit step value `tmp ← r - q * b + carry` shared by the loop; its
range, the running borrow's range, and the value-level identity with mathlib's subtraction on
`Nat.ofDigits` values are the `Prop`-valued companions of the source-facing item
`Ch3/Exercise_3_7_5.lean`.
-/

public section

namespace Ch3

/-- Exercise 3.7.5, the multiply-subtract core: `mulSub B q borrow rs bs` processes the running
little-endian base-`B` digit vector `rs` and the divisor's digit vector `bs` with multiplier `q` and
incoming borrow `borrow : ℤ`, using the source's reduction step
`(carry, rᵢ) ← QuoRem(rᵢ - q * bᵢ + carry, B)`, and returns the result digit vector together with
the
final borrow produced. The recursion consumes the low digits while both vectors are nonempty, then
propagates the remaining borrow into the high digits of `rs`; this is the inner loop of lines 7–10
of
Fig. 3.1. -/
def mulSub (B : ℕ) (q : ℕ) (borrow : ℤ) (rs bs : List ℕ) : List ℕ × ℤ :=
  match rs, bs with
  | r :: rs', b :: bs' =>
      let tmp : ℤ := (r : ℤ) - (q : ℤ) * (b : ℤ) + borrow
      let carry := tmp / (B : ℤ)
      let ri := tmp % (B : ℤ)
      let s := mulSub B q carry rs' bs'
      (ri.toNat :: s.1, s.2)
  | r :: rs', [] =>
      let tmp : ℤ := (r : ℤ) + borrow
      let carry := tmp / (B : ℤ)
      let ri := tmp % (B : ℤ)
      let s := mulSub B q carry rs' []
      (ri.toNat :: s.1, s.2)
  | [], _ => ([], borrow)

/-- `mulSub B q borrow rs bs` unfolds to the explicit recursion: the low digits are consumed
pairwise through the step `(carry, rᵢ) ← QuoRem(rᵢ - q * bᵢ + carry, B)`, the remaining high digits
of `rs` are padded with the running borrow, and an exhausted `rs` returns the result digits built so
far together with the current borrow. -/
theorem mulSub_def (B : ℕ) (q : ℕ) (borrow : ℤ) (rs bs : List ℕ) :
    mulSub B q borrow rs bs =
      (match rs, bs with
       | r :: rs', b :: bs' =>
           let tmp : ℤ := (r : ℤ) - (q : ℤ) * (b : ℤ) + borrow
           let carry := tmp / (B : ℤ)
           let ri := tmp % (B : ℤ)
           let s := mulSub B q carry rs' bs'
           (ri.toNat :: s.1, s.2)
       | r :: rs', [] =>
           let tmp : ℤ := (r : ℤ) + borrow
           let carry := tmp / (B : ℤ)
           let ri := tmp % (B : ℤ)
           let s := mulSub B q carry rs' []
           (ri.toNat :: s.1, s.2)
       | [], _ => ([], borrow)) :=
  sorry

/-- The base case of `mulSub`: an exhausted running-digit vector `rs` contributes no further result
digits and the current borrow is returned unchanged, i.e.
`mulSub B q borrow [] bs = ([], borrow)`. -/
theorem mulSub_nil (B : ℕ) (q : ℕ) (borrow : ℤ) (bs : List ℕ) :
    mulSub B q borrow [] bs = ([], borrow) :=
  sorry

/-- One step of the source's multiply-subtract at the digit pair `rᵢ, bᵢ`: on
`mulSub B q borrow (r :: rs') (b :: bs')` the step `tmp ← rᵢ - q * bᵢ + carry` is reduced by
`(carry, rᵢ) ← QuoRem(tmp, B)`, whose components are mathlib's floor quotient `tmp / (B : ℤ)`
(`Int.ediv`) and remainder `tmp % (B : ℤ)` (`Int.emod`). The new digit is the remainder and the new
borrow is the quotient, i.e.
`mulSub B q borrow (r :: rs') (b :: bs')`
`= ((r - q * b + borrow) % B).toNat :: (mulSub B q ((r - q * b + borrow) / B) rs' bs').1`
together with the final borrow `(mulSub B q ((r - q * b + borrow) / B) rs' bs').2`. -/
theorem mulSub_cons (B : ℕ) (q : ℕ) (borrow : ℤ) (r : ℕ) (rs' : List ℕ) (b : ℕ) (bs' : List ℕ) :
    mulSub B q borrow (r :: rs') (b :: bs') =
      ((((r : ℤ) - (q : ℤ) * (b : ℤ) + borrow) % (B : ℤ)).toNat ::
          (mulSub B q (((r : ℤ) - (q : ℤ) * (b : ℤ) + borrow) / (B : ℤ)) rs' bs').1,
        (mulSub B q (((r : ℤ) - (q : ℤ) * (b : ℤ) + borrow) / (B : ℤ)) rs' bs').2) :=
  sorry

/-- Exercise 3.7.5, the loop step value: `mulSubStep q r b carry = r - q * b + carry`, the value
`tmp` assigned in line 8, `tmp ← r_{i+j} - qᵢ b_j + carry`, as an integer before it is reduced by
`(carry, r_{i+j}) ← QuoRem(tmp, B)`. -/
def mulSubStep (q r b : ℕ) (carry : ℤ) : ℤ :=
  (r : ℤ) - (q : ℤ) * (b : ℤ) + carry

/-- The unfolding companion for `mulSubStep`, exposing the loop step value
`mulSubStep q r b carry = r - q * b + carry`. -/
theorem mulSubStep_def (q r b : ℕ) (carry : ℤ) :
    mulSubStep q r b carry = (r : ℤ) - (q : ℤ) * (b : ℤ) + carry :=
  sorry

end Ch3

end
