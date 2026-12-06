/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation
public import Mathlib.Data.Nat.Size

/-!
# Bit-length bounds for the quotient `a / b`

This module is the reusable foundation for `Ch3/Exercise_3_7_15.lean` (source Exercise 3.24,
cited in §4.1 as the ingredient for the Euclid-algorithm cost bound of Theorem 4.2). The source
asks: for `a, b ∈ ℤ` with `a ≥ b > 0` and `q := ⌊a/b⌋`,

`len (a) - len (b) - 1 ≤ len (q) ≤ len (a) - len (b) + 1`,

where `len` is the bit length (`Int.bitLength` off zero, equivalently `Nat.size`).

On the positive range the `ℤ` reading of the source is exactly the `ℕ` reading: for `a ≠ 0` the
chapter's owner satisfies `Int.bitLength a = a.natAbs.size` (`Ch3/Definition_3_7_1.lean`), so the
reusable mathematical content is stated here on `ℕ`, at the source's own hypothesis strength
`0 < b` and `b ≤ a`, with the quotient read directly as `a / b`. The two directions of the
displayed chain are independent, so they are two atomic owners:

* `Nat.sub_size_sub_one_le_size_div` — the lower bound, via `a ≤ b * (a / b + 1)`;
* `Nat.size_div_le_sub_size_add_one` — the upper bound, via `b * (a / b) ≤ a` and the
  power-of-two characterization of `Nat.size`.

Mathlib owns `Nat.size`, `Nat.size_le`, `Nat.size_le_size`, `Nat.size_pos`, `Nat.div_le_self` and
`Nat.log_div_base`, but contains no bound on the bit length of a quotient, so both halves are new.
-/

public section

namespace Nat

/-- Source Exercise 3.24, lower bound: for naturals with `0 < b` and `b ≤ a`, the bit length of the
quotient loses at most one bit beyond the difference of the bit lengths,
`size a - size b - 1 ≤ size (a / b)`. With `len = Nat.size` this is the left half
`len (a) - len (b) - 1 ≤ len (q)` of the source's displayed chain at `q = a / b`. The subtraction
is `Nat` truncated subtraction. -/
theorem sub_size_sub_one_le_size_div (a b : ℕ) (hb : 0 < b) (hba : b ≤ a) :
    size a - size b - 1 ≤ size (a / b) :=
  sorry

/-- Source Exercise 3.24, upper bound: for naturals with `0 < b` and `b ≤ a`, the bit length of the
quotient gains at most one bit beyond the difference of the bit lengths,
`size (a / b) ≤ size a - size b + 1`. With `len = Nat.size` this is the right half
`len (q) ≤ len (a) - len (b) + 1` of the source's displayed chain at `q = a / b`; it is the
ingredient the §4.1 Euclid-algorithm cost argument telescopes as
`len (q i) ≤ len (r (i - 1)) - len (r i) + 1`. The subtraction is `Nat` truncated subtraction. -/
theorem size_div_le_sub_size_add_one (a b : ℕ) (hb : 0 < b) (hba : b ≤ a) :
    size (a / b) ≤ size a - size b + 1 :=
  sorry

end Nat

end
