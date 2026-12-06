/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_15_DivisionLength

/-!
# Exercise 3.7.15: bit-length bounds for the quotient `⌊a / b⌋`

The source (Exercise 3.24) asks: for `a, b ∈ ℤ` with `a ≥ b > 0` and `q := ⌊a/b⌋`, show that

`len (a) - len (b) - 1 ≤ len (q) ≤ len (a) - len (b) + 1`,

where `len` is the bit length of §3.3.5, the chapter's owner `Int.bitLength`
(`Ch3.Remark_3_7_9_Representation.lean`, re-exported by `Ch3.Definition_3_7_1`), which is
`⌊log₂ |a|⌋ + 1` off zero and records `len 0 = 1` at zero.

The source's `q = ⌊a/b⌋` is read directly as the integer division `a / b`; on the range `0 < b` it
agrees with the floor. The displayed chain is a conjunction of two independent inequalities, split
atomically as `(1)` the lower bound and `(2)` the upper bound. For `0 < b ≤ a` the operands `a`, `b`
and the quotient `a / b` are all non-zero, so `Int.bitLength` is `Nat.size` of the `natAbs`, and the
two `ℤ` statements are thin bridges to the reusable `ℕ` cores
`Nat.sub_size_sub_one_le_size_div` and `Nat.size_div_le_sub_size_add_one` of
`Ch3.Exercise_3_7_15_DivisionLength`. The upper half is cited again in §4.1 for the
Euclid-algorithm running-time bound of Theorem 4.2.
-/

public section

namespace Int

/-- Exercise 3.7.15 (1): (source Exercise 3.24, lower bound) for `a, b ∈ ℤ` with `0 < b` and
`b ≤ a`, the bit length of the quotient `q = a / b = ⌊a/b⌋` loses at most one bit beyond the
difference of the bit lengths, `len (a) - len (b) - 1 ≤ len (q)`, i.e.
`bitLength a - bitLength b - 1 ≤ bitLength (a / b)`, with `len = Int.bitLength` (`= Nat.size` off
zero). The subtraction is `Int` truncated subtraction; the reusable `ℕ` core is
`Nat.sub_size_sub_one_le_size_div`. -/
theorem bitLength_div_ge_sub_one (a b : ℤ) (hb : 0 < b) (hba : b ≤ a) :
    bitLength a - bitLength b - 1 ≤ bitLength (a / b) :=
  sorry

/-- Exercise 3.7.15 (2): (source Exercise 3.24, upper bound) for `a, b ∈ ℤ` with `0 < b` and
`b ≤ a`, the bit length of the quotient `q = a / b = ⌊a/b⌋` gains at most one bit beyond the
difference of the bit lengths, `len (q) ≤ len (a) - len (b) + 1`, i.e.
`bitLength (a / b) ≤ bitLength a - bitLength b + 1`, with `len = Int.bitLength` (`= Nat.size` off
zero). The subtraction is `Int` truncated subtraction. This is the right half of the source's
displayed chain, whose `ℕ` core `Nat.size_div_le_sub_size_add_one` is telescoped in §4.1 for the
Euclid-algorithm cost bound of Theorem 4.2. -/
theorem bitLength_div_le_sub_add_one (a b : ℤ) (hb : 0 < b) (hba : b ≤ a) :
    bitLength (a / b) ≤ bitLength a - bitLength b + 1 :=
  sorry

end Int

-- Canonical anchors for this item: the chapter's `len` owner and its `ℕ` reading, the `size ↔ 2 ^ ·`
-- API, the division API, and the two `ℕ` cores of the source's displayed chain.
#check Int.bitLength
#check Int.IsBitLength
#check Int.bitLength_eq_size_of_ne_zero'
#check Nat.size
#check Nat.size_le
#check Nat.size_le_size
#check Nat.div_le_self
#check Nat.le_div_iff_mul_le
#check Nat.sub_size_sub_one_le_size_div
#check Nat.size_div_le_sub_size_add_one

end
