/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

/-!
# The `e`-bit complement and the 2's-complement negation rule

Fix a bit width `e`. The `e`-bit complement of a natural number `a < 2 ^ e` is the number
`ã := 2 ^ e - 1 - a` whose `e`-bit binary expansion is obtained from that of `a` by inverting
every bit; it again satisfies `ã < 2 ^ e`. Inverting the bits therefore pairs up the numbers
`a + ã = 2 ^ e - 1`, and inversion is an involution on `{0, …, 2 ^ e - 1}`.

The arithmetic of negatives modulo `2 ^ e` is expressed by the congruence
`ã + 1 ≡ -a [ZMOD 2 ^ e]`, i.e. `ã + 1 ≡ 2 ^ e - a (mod 2 ^ e)`: incrementing the all-bits-flipped
pattern of `a` yields a representative of `-a`. This is the rule for computing negatives in
2's-complement arithmetic, which is arithmetic modulo `2 ^ e`.

`-a` has no natural-number image, so the primary form of the congruence lives over `ℤ` in the
canonical owner `Int.ModEq`; the `ℕ`-level restatement is recovered through
`Int.natCast_modEq_iff`.
-/

@[expose] public section

namespace Nat

/-- The `e`-bit complement of `a`, given by `compl e a = 2 ^ e - 1 - a`. For `a < 2 ^ e` this
inverts the `e` bits in the binary expansion of `a` and again lies in `{0, …, 2 ^ e - 1}`
(see `Nat.compl_lt`), and it is the unique partner of `a` under `a + ã = 2 ^ e - 1`
(see `Nat.add_compl`). -/
def compl (e a : ℕ) : ℕ := 2 ^ e - 1 - a

/-- The `e`-bit complement of `a` lies in `{0, …, 2 ^ e - 1}` whenever `a` does: if `a < 2 ^ e`
then `compl e a < 2 ^ e`. -/
theorem compl_lt {e a : ℕ} (ha : a < 2 ^ e) : compl e a < 2 ^ e :=
  sorry

/-- The all-ones sum identity for the `e`-bit complement: for `a < 2 ^ e` one has
`a + compl e a = 2 ^ e - 1`, so inverting every bit pairs `a` with `2 ^ e - 1 - a`. -/
theorem add_compl {e a : ℕ} (ha : a < 2 ^ e) : a + compl e a = 2 ^ e - 1 :=
  sorry

/-- The `e`-bit complement is an involution on `{0, …, 2 ^ e - 1}`: for `a < 2 ^ e`,
`compl e (compl e a) = a`. -/
theorem compl_compl {e a : ℕ} (ha : a < 2 ^ e) : compl e (compl e a) = a :=
  sorry

end Nat

namespace Int.ModEq

/-- For a positive bit width `e` and `a < 2 ^ e` with `e`-bit complement `ã = Nat.compl e a`,
one has `ã + 1 ≡ -a [ZMOD 2 ^ e]`: incrementing the all-bits-flipped pattern of `a`
represents the negative of `a` modulo `2 ^ e`. This is the rule for computing negatives in
2's-complement arithmetic. -/
theorem compl_add_one {e a : ℕ} (hpos : 0 < e) (ha : a < 2 ^ e) :
    ((Nat.compl e a : ℤ) + 1) ≡ -(a : ℤ) [ZMOD 2 ^ e] :=
  sorry

/-- The natural-number restatement of the 2's-complement negation rule: for a positive bit
width `e` and `a < 2 ^ e`, the `e`-bit complement `ã = Nat.compl e a` satisfies
`ã + 1 ≡ 2 ^ e - a [MOD 2 ^ e]`. -/
theorem compl_add_one_nat {e a : ℕ} (hpos : 0 < e) (ha : a < 2 ^ e) :
    Nat.compl e a + 1 ≡ 2 ^ e - a [MOD 2 ^ e] :=
  sorry

end Int.ModEq
