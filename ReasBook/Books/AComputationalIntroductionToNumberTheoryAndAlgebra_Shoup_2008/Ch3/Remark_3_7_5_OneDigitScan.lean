/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem

/-!
# Remark 3.7.5: the single-digit-divisor (`ell = 1`) descending division scan

Reusable foundation for `Ch3/Remark_3_7_5.lean` (source Remark 3.7.5, §3.3.4).
In the case `ell = 1`, i.e. a one-digit base-`B` divisor `b0`, the division-with-remainder
algorithm reduces to the scan

`hi ← 0`, then for `i = k - 1` down to `0`: `tmp ← hi · B + a_i`,
`(q_i, hi) ← QuoRem(tmp, b0)`, finally outputting `q = (q_{k-1} ⋯ q_0)_B` and the
remainder `hi`.

The digit vector `a` is an explicit `List Nat` in little-endian storage order
`a = [a_0, …, a_{k-1}]`, so its value is `Ch3.oneDigitDivScanInput B a = Nat.ofDigits B a`; the
source's display order is the reversed list `a.reverse = [a_{k-1}, …, a_0]`, and
`Ch3.oneDigitDivScanInput B a.reverse = Nat.ofDigits B a.reverse` reads that displayed numeral.
`Ch3.oneDigitDivScan` processes the digits from the last index down to `0` and emits the quotient
digits as the display-order list
`[q_{k-1}, …, q_0]`; `Ch3.oneDigitDivScanQuotientDisplay` reads that list with `Nat.ofDigits`,
giving the source's displayed quotient `q = (q_{k-1} ⋯ q_0)_B`.
`Ch3.oneDigitDivScanCount B a` counts the digit operations of the source's `O(k)` claim: per digit
two high-order base-`B` digits are extracted under Theorem 3.7.1 and one division of a
`tmp < B ^ 2` by `b0` is performed, a constant number `Ch3.oneDigitDivScanStepCost` of unit-cost
operations, i.e. `a.length * Ch3.oneDigitDivScanStepCost` in total.

The scan is plain computable `Nat` data; the correctness, range, and cost claims are `Prop`-valued
declarations in the source-facing target. The one reduction step is
`Ch3.oneDigitDivScanStep`, whose components are `Nat.div`/`Nat.mod`, the `Nat` counterpart of the
chapter's `Ch3.QuoRem` pair on `ℤ`; no division owner is redefined here.
-/

public section

namespace Ch3

/-- Remark 3.7.5, one loop update: with running register `hi`, digit `d`, base `B`, and divisor
`b0`, the source's `tmp ← hi * B + d` followed by `(q, hi) ← QuoRem(tmp, b0)` returns the pair
`(tmp / b0, tmp % b0)`. -/
def oneDigitDivScanStep (B b0 hi d : Nat) : Nat × Nat :=
  ((hi * B + d) / b0, (hi * B + d) % b0)

/-- Remark 3.7.5, the descending scan: `oneDigitDivScan B b0 i a hi` first performs one step on
the top digit at index `i` (the read is total via `List.getD`), recurses with the updated register
on the remaining indices `i - 1, …, 0` of the unchanged list `a`, and finally places the produced
quotient digit `q_i` at the head of the lower quotient digits. After `k` iterations it has visited
the indices `k - 1, …, 0` in this order, and it returns the quotient digit list
`[q_{k-1}, …, q_0]` (the source's display order) together with the final register, the
remainder. -/
def oneDigitDivScan (B b0 : Nat) : Nat → List Nat → Nat → List Nat × Nat
  | 0, _, hi => ([], hi)
  | i + 1, a, hi =>
      let low := oneDigitDivScan B b0 i a (oneDigitDivScanStep B b0 hi (a.getD i 0)).2
      ((oneDigitDivScanStep B b0 hi (a.getD i 0)).1 :: low.1, low.2)

/-- Defining unfolding of `oneDigitDivScan` on a positive number of remaining iterations: a step at
index `i` followed by the scan of the lower indices `i - 1, …, 0`, with the quotient digit
`q_i` placed before the lower quotient digits. -/
theorem oneDigitDivScan_succ (B b0 : Nat) (i : Nat) (a : List Nat) (hi : Nat) :
    oneDigitDivScan B b0 (i + 1) a hi =
      ((oneDigitDivScanStep B b0 hi (a.getD i 0)).1 ::
          (oneDigitDivScan B b0 i a (oneDigitDivScanStep B b0 hi (a.getD i 0)).2).1,
        (oneDigitDivScan B b0 i a (oneDigitDivScanStep B b0 hi (a.getD i 0)).2).2) :=
  sorry

/-- Defining unfolding of `oneDigitDivScan` at zero: no digit remains, the quotient digit list is
empty and the register `hi` is returned unchanged. -/
theorem oneDigitDivScan_zero (B b0 : Nat) (a : List Nat) (hi : Nat) :
    oneDigitDivScan B b0 0 a hi = ([], hi) :=
  sorry

/-- The scan returns one quotient digit per processed digit. -/
theorem oneDigitDivScan_length (B b0 : Nat) (i : Nat) (a : List Nat) (hi : Nat) :
    (oneDigitDivScan B b0 i a hi).1.length = i :=
  sorry

/-- Remark 3.7.5, just the final register: `oneDigitDivScanValue B b0 i a hi` is the second
component of the scan, the source's final `hi` (the remainder). -/
def oneDigitDivScanValue (B b0 : Nat) (i : Nat) (a : List Nat) (hi : Nat) : Nat :=
  (oneDigitDivScan B b0 i a hi).2

/-- Defining unfolding of `oneDigitDivScanValue`: it is the second component of the scan. -/
theorem oneDigitDivScanValue_eq (B b0 : Nat) (i : Nat) (a : List Nat) (hi : Nat) :
    oneDigitDivScanValue B b0 i a hi = (oneDigitDivScan B b0 i a hi).2 :=
  sorry

/-- Remark 3.7.5, the source's input digit vector as a base-`B` number, stored little-endian as
`a = [a_0, …, a_{k-1}]`: `oneDigitDivScanInput B a = Nat.ofDigits B a = (a_{k-1} ⋯ a_0)_B`. -/
def oneDigitDivScanInput (B : Nat) (a : List Nat) : Nat :=
  Nat.ofDigits B a

/-- Remark 3.7.5, the quotient readout: `oneDigitDivScanQuotientDisplay B b0 a hi` is the value
`Nat.ofDigits B w` of the display-order quotient digit list
`w = (oneDigitDivScan B b0 a.length a hi).1 = [q_{k-1}, …, q_0]`, i.e. the source's numeral
`q = (q_{k-1} ⋯ q_0)_B`. -/
def oneDigitDivScanQuotientDisplay (B b0 : Nat) (a : List Nat) (hi : Nat) : Nat :=
  Nat.ofDigits B (oneDigitDivScan B b0 a.length a hi).1

/-- Remark 3.7.5, the running register `hiᵢ` at a scan boundary: after the scan has processed
the high-order indices `k - 1, …, i`, starting from `hi ← 0` on the `k`-digit vector
`a = [a_0, …, a_{k-1}]`, the value `oneDigitDivScanRegister B b0 i a` is the current register
`hiᵢ`, and the processed high-order part is the value
`hiᵢ * B ^ i + Nat.ofDigits B (a.take i)`. It is the left operand of the next
`tmp ← hi · B + a_{i-1}` when `0 < i` and the output remainder when `i = 0`. -/
def oneDigitDivScanRegister (B b0 : Nat) (i : Nat) (a : List Nat) : Nat :=
  oneDigitDivScanValue B b0 (a.length - i) a 0

/-- The full scan of the source: `hi ← 0` followed by the loop over all digits of `a`. -/
def oneDigitDivScanFull (B b0 : Nat) (a : List Nat) : List Nat × Nat :=
  oneDigitDivScan B b0 a.length a 0

/-- One unit-cost digit operation of the source's scan: per digit it extracts the two high-order
base-`B` digits of the running register (under Theorem 3.7.1 for `B = 2 ^ t`) and performs the
single-digit division `QuoRem(tmp, b0)` with `tmp = hi * B + d < B ^ 2`; a constant number of
`O(1)` operations of the chapter's model (Assumption 3.3.1). -/
def oneDigitDivScanStepCost : Nat := 1

/-- Remark 3.7.5, the digit-operation count of the `O(k)` claim: the source's scan performs a
constant number `oneDigitDivScanStepCost` of unit-cost digit operations per scanned digit, so the
count is `a.length * Ch3.oneDigitDivScanStepCost`. The base `B` is input data, not part of the
count. -/
def oneDigitDivScanCount (_B : Nat) (a : List Nat) : Nat :=
  a.length * oneDigitDivScanStepCost

/-- The digit-operation count of the `k`-digit scan is at most `k` times the constant
`Ch3.oneDigitDivScanStepCost` cost of one digit operation, the source's linear `O(k)`
digit-operation parameter. -/
theorem oneDigitDivScanCount_le (B : Nat) (a : List Nat) :
    oneDigitDivScanCount B a ≤ a.length * oneDigitDivScanStepCost :=
  sorry

/-- One general scan step on a nonempty digit stack, read from the source's display order: with the
digit vector stored little-endian, `oneDigitDivScanLast B b0 hi a` extracts the current digit
`a.getLast` (for `a ≠ []`, a base-`B` digit of the displayed vector `a.reverse`), updates the
register `(q, hi') ← QuoRem(hi * B + a.getLast, b0)`, prepends the quotient digit `q` to the
quotient digits read out from the lower-order digits `a.dropLast`, and returns the final register.
It is the loop step of Remark 3.7.5 in the source's most-significant-first reading, namely
`oneDigitDivScan` run on the reversed digit vector. -/
def oneDigitDivScanLast (B b0 : Nat) (hi : Nat) (a : List Nat) : List Nat × Nat :=
  oneDigitDivScan B b0 a.length a.reverse hi

end Ch3

end
