/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Range
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic

/-!
# Right-to-left exponentiation-by-squaring primitives in `ZMod n`

This module is the reusable foundation for `Ch3/Exercise_3_8_2.lean` (source Exercise 3.33). The
source works in the residue ring `Z_n = ZMod n` with a base `α ∈ Z_n` and a non-negative exponent
`e`, and observes that the repeated-squaring algorithm presented earlier scans the bits of `e` from
left to right (high order to low order). The exercise asks for an algorithm with the same
complexity that scans the bits from right to left (low order to high order): maintain an
accumulator `β` together with the running square `γ = α ^ (2 ^ i)`, and, for the bit positions
`i = 0, …, len e - 1` in increasing order, multiply `β ← β * γ` when the bit `b i` of `e` is set
and then square `γ ← γ * γ`.

The primitive data owners here are:

- `rightToLeftPow`, the computed value `β` of the right-to-left scan, the analogue of mathlib's
  left-to-right `npowBinRec`;
- `squareCount`, the number `len e = Nat.size e` of squarings `γ ← γ * γ`;
- `multCount`, the number of set bits of `e`, i.e. the number of conditional multiplications
  `β ← β * γ`.

These are non-`Prop` data: each is a deterministic function of its inputs and none is obtained from
a proof obligation. The bit `b i` of the source is `Nat.testBit e i`, the bit length `len e` is
`Nat.size e`, and the scan range is `List.range e.size`. The theorem statements about them live in
the source-facing target file.
-/

open Nat

public section

namespace Ch3

namespace RightToLeftPow

/-- The source's right-to-left exponentiation: starting from the pair `(β, γ) = (1, α)`, scan the
bit positions `j = 0, …, len e - 1` of `e` in increasing order (low order to high order), replacing
the pair by `(β * γ, γ * γ)` when the bit `b j` of `e` is set and by `(β, γ * γ)` otherwise; the
output `β` is the computed power. It is the right-to-left analogue of mathlib's left-to-right
square-and-multiply `npowBinRec`. -/
def rightToLeftPow (n : ℕ) (α : ZMod n) (e : ℕ) : ZMod n :=
  ((List.range e.size).foldl
    (fun βγ j => if e.testBit j then (βγ.1 * βγ.2, βγ.2 * βγ.2) else (βγ.1, βγ.2 * βγ.2))
    (1, α)).1

/-- The number of squarings `γ ← γ * γ` of the source's right-to-left loop: one for each bit
position `j = 0, …, len e - 1`, i.e. the bit length `len e = Nat.size e` of `e`. -/
def squareCount (e : ℕ) : ℕ :=
  e.size

/-- The number of conditional multiplications `β ← β * γ` of the source's right-to-left loop: one
for each set bit `b j` of `e`, i.e. the number of bit positions `j < len e` with `testBit e j`
true. This is at most `len e`, the source's "at most `len e` additional multiplications". -/
def multCount (e : ℕ) : ℕ :=
  (List.range e.size).countP (fun j => e.testBit j)

/-- Unfolding of `rightToLeftPow`: the output `β` of the fold over the bit positions
`j = 0, …, len e - 1` that carries the pair `(β, γ)` from `(1, α)` by the step
`(β, γ) ↦ (if b j then β * γ else β, γ * γ)`. -/
theorem rightToLeftPow_def (n : ℕ) (α : ZMod n) (e : ℕ) :
    rightToLeftPow n α e =
      ((List.range e.size).foldl
        (fun βγ j => if e.testBit j then (βγ.1 * βγ.2, βγ.2 * βγ.2) else (βγ.1, βγ.2 * βγ.2))
        (1, α)).1 :=
  sorry

/-- Unfolding of `squareCount`: the loop performs exactly `len e = Nat.size e` squarings. -/
theorem squareCount_def (e : ℕ) : squareCount e = e.size :=
  sorry

/-- Unfolding of `multCount`: the loop performs exactly one conditional multiplication per set bit
`j < len e` of `e`. -/
theorem multCount_def (e : ℕ) :
    multCount e = (List.range e.size).countP (fun j => e.testBit j) :=
  sorry

/-- Correctness of the right-to-left loop: computing `β` by scanning the bits of `e` from low order
to high order yields `α ^ e`, i.e. `rightToLeftPow n α e = α ^ e`. -/
theorem rightToLeftPow_eq_pow (n : ℕ) (α : ZMod n) (e : ℕ) :
    rightToLeftPow n α e = α ^ e :=
  sorry

/-- The source's squaring budget: the right-to-left algorithm uses `squareCount e = len e`
squarings `γ ← γ * γ`, one per bit position `j = 0, …, len e - 1`. -/
theorem squareCount_le (e : ℕ) : squareCount e ≤ e.size :=
  sorry

/-- The source's multiplication budget: the right-to-left algorithm uses at most `len e` additional
multiplications `β ← β * γ`, one per set bit of `e`, i.e. `multCount e ≤ e.size`. -/
theorem multCount_le (e : ℕ) : multCount e ≤ e.size :=
  sorry

/-- The value owner at the zero exponent: with `e = 0` no bit position is scanned and the
accumulator is left at its initial value `1`, so `rightToLeftPow n α 0 = 1`. -/
theorem rightToLeftPow_zero (n : ℕ) (α : ZMod n) : rightToLeftPow n α 0 = 1 :=
  sorry

/-- The value owner at the exponent one: the single set bit `b 0` of `e = 1` triggers the one
conditional multiplication, so `rightToLeftPow n α 1 = α`. -/
theorem rightToLeftPow_one (n : ℕ) (α : ZMod n) : rightToLeftPow n α 1 = α :=
  sorry

end RightToLeftPow

end Ch3
