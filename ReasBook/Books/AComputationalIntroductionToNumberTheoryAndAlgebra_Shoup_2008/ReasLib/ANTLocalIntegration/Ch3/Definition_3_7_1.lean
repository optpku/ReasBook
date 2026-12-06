/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation
public import Mathlib.Data.Nat.Size

/-!
# Definition 3.7.1: the bit length `len` and `ℓ`-bit integers

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 80.







The value function `len` is the section's canonical owner `Int.bitLength`, already introduced as
reusable foundation in `Ch3.Remark_3_7_9_Representation`:
`Int.bitLength a := max 1 a.natAbs.size`, which is `⌊log₂ |a|⌋ + 1 = Nat.size a.natAbs`
off zero and records the source's `len 0 = 1` convention at zero. This item reuses that owner
rather than re-declaring it, and adds only thin source-facing bridges: the `ℓ`-bit-integer
reading, the defining value of `len` at zero and off zero, and the "Notice that" two-sided
power inequality.
-/

public section

namespace Int

/-- Definition 3.7.1 (1): the source's `ℓ`-bit integer reading — "if `len (a) = ℓ`, we say that `a`
is an `ℓ`-bit integer". The source's notion is captured as the `Prop` predicate `IsBitLength a ℓ`,
namely the equality `bitLength a = ℓ` of the already-defined length owner. -/
def IsBitLength (a : ℤ) (ℓ : ℕ) : Prop :=
  bitLength a = ℓ

/-- Definition 3.7.1 (2): companion of the `ℓ`-bit integer reading — the defining characterization of
the source's notion, `a` is an `ℓ`-bit integer iff `len (a) = ℓ`. -/
theorem isBitLength_iff (a : ℤ) (ℓ : ℕ) : IsBitLength a ℓ ↔ bitLength a = ℓ :=
  sorry

/-- Definition 3.7.1 (3): (`len` off zero) for `a ≠ 0` the source's `len (a)` is
`⌊log₂ |a|⌋ + 1`, the number of bits of `|a|`, i.e. `Nat.size a.natAbs`. -/
theorem bitLength_eq_size_of_ne_zero' {a : ℤ} (ha : a ≠ 0) : bitLength a = a.natAbs.size :=
  sorry

/-- Definition 3.7.1 (4): (`len` at zero) the source's case `len (a) := 1` when `a = 0`. -/
theorem bitLength_zero' : bitLength 0 = 1 :=
  sorry

/-- Definition 3.7.1 (5): (companion) the source's `len` is always at least `1`, since
`bitLength a = max 1 a.natAbs.size`; the length function never returns `0`. -/
theorem one_le_bitLength (a : ℤ) : 1 ≤ bitLength a :=
  sorry

/-- Definition 3.7.1 (6): ("Notice that", upper bound) for an `ℓ`-bit integer `a`, equivalently
`a.natAbs < 2 ^ ℓ`, this is the right-hand half `ℓ ≤ log₂ a + 1` of the source's
`log₂ a < ℓ ≤ log₂ a + 1`. -/
theorem natAbs_lt_two_pow_IsBitLength {a : ℤ} {ℓ : ℕ} (h : IsBitLength a ℓ) :
    a.natAbs < 2 ^ ℓ :=
  sorry

/-- Definition 3.7.1 (7): ("Notice that", lower bound) for a *positive* `ℓ`-bit integer `a`,
`2 ^ (ℓ - 1) ≤ a`, the left-hand half `log₂ a < ℓ` of the source's `log₂ a < ℓ ≤ log₂ a + 1`.
The positivity hypothesis `0 < a` is part of the source, which only notices the inequality for a
positive `a`; without it the bound fails at `a = 0`, `ℓ = 0`. -/
theorem two_pow_sub_one_le_natAbs_of_IsBitLength {a : ℤ} {ℓ : ℕ} (ha : 0 < a)
    (h : IsBitLength a ℓ) : 2 ^ (ℓ - 1) ≤ a :=
  sorry

end Int

-- Definition 3.7.1: canonical anchors for the length function `len` and its `ℓ`-bit reading.
#check Int.bitLength
#check Int.IsBitLength
#check Int.isBitLength_iff
#check Int.one_le_bitLength
#check Int.bitLength_zero'
#check Int.bitLength_eq_size_of_ne_zero'
#check Int.natAbs_lt_two_pow_IsBitLength
#check Int.two_pow_sub_one_le_natAbs_of_IsBitLength
#check Nat.size
#check Nat.size_pos
