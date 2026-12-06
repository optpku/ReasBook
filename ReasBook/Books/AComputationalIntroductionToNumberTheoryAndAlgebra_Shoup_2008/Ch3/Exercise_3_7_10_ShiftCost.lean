/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size

/-!
# Cost data for left-shifting an unsigned integer by `s` bits

This module is the reusable foundation for `Ch3/Exercise_3_7_10.lean` (source Exercise 3.20). The
source asks for an algorithm that shifts a given unsigned integer `a` to the left by a specified
number of bits `s`, that is, computes `b := a * 2 ^ s`, in time linear in the number of digits of
the output.

For `ℕ` the bit shift `a <<< s` is exactly the multiplication `a * 2 ^ s`
(`Nat.shiftLeft_eq_mul_pow`), and the chapter's `len a`, the bit length, is `Nat.size a`. The two
primitive data owners here are the shifted value `shiftLeftBits a s` (the source's `b`) and the
running-time numerator `shiftLeftSteps a s`, the number of digits written by the write-out
algorithm, namely the `s` appended zero bits together with the `Nat.size a` bits of `a`. Both are
plain `ℕ`-valued functions of their inputs, so the non-`Prop` data is fully explicit.
-/

public section

namespace Nat

/-- The source's output `b := a * 2 ^ s`: the unsigned integer `a` shifted left by `s` bits, the
`ℕ`-valued datum of the algorithm. By `Nat.shiftLeft_eq_mul_pow` this is `a * 2 ^ s`. -/
def shiftLeftBits (a s : ℕ) : ℕ :=
  a <<< s

/-- The running-time numerator of the source's shift algorithm: shifting left by `s` bits appends
`s` zero bits at the low end of the `len a = Nat.size a` bits of `a`, so the routine writes
`s + Nat.size a` output digits, each in constant time. This is the step count against which the
source's "linear in the number of digits of the output" running time is measured. -/
def shiftLeftSteps (a s : ℕ) : ℕ :=
  s + size a

/-- Unfolding companion exposing the concrete data of the source's output `b := a * 2 ^ s`
as the bit shift `a <<< s`. -/
theorem shiftLeftBits_def (a s : ℕ) : shiftLeftBits a s = a <<< s :=
  sorry

/-- The bit length of the shifted value, `len (a <<< s) = len a + s` for nonzero `a`: the output
`shiftLeftBits a s` has exactly `Nat.size a + s` bits, bridging to `Nat.size_shiftLeft`. This is the
canonical form of the source's "number of digits of the output" and the size ingredient of the cost
bound. -/
theorem shiftLeftBits_size {a : ℕ} (ha : a ≠ 0) (s : ℕ) :
    size (shiftLeftBits a s) = size a + s :=
  sorry

end Nat

end
