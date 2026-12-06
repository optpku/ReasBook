/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

/-!
# Balanced correction of a least-nonnegative residue (Remark 4.4.1)

The integer operation behind Remark 4.4.1: given a modulus `n > 0` and an integer `a` with
`0 ≤ a < n`, the balanced correction is `a` when `2 * a < n` and `a - n` otherwise. The
condition `2 * a < n` is the integer-safe form of the source's `a < n / 2`, matching the
algorithm's correction step in `Ch4.Matrix.Algorithm.balancedResidue`.

The correction is explicit data; the congruence, the interval bounds, and the comparison with
the canonical balanced reduction `Int.bmod` are separate statements.
-/

public section

namespace Ch4

/-- The balanced correction of a residue: for a modulus `n` and an integer `a`, it returns `a` if
`2 * a < n` and `a - n` otherwise. When `0 ≤ a < n`, this is the source's correction "subtract
`n` from `a` if `a ≥ n/2`". -/
def leastNonnegativeBalancedResidue (n a : ℤ) : ℤ :=
  if 2 * a < n then a else a - n

/-- Defining equation of the balanced correction: it is `a` when `2 * a < n`, and `a - n`
otherwise. -/
theorem leastNonnegativeBalancedResidue_apply (n a : ℤ) :
    leastNonnegativeBalancedResidue n a = if 2 * a < n then a else a - n :=
  sorry

/-- The correction leaves `a` unchanged in the lower half, `2 * a < n` (the source's
`a < n/2`). -/
theorem leastNonnegativeBalancedResidue_eq_self {n a : ℤ} (h : 2 * a < n) :
    leastNonnegativeBalancedResidue n a = a :=
  sorry

/-- The correction subtracts `n` in the upper half, `n ≤ 2 * a` (the source's `a ≥ n/2`). -/
theorem leastNonnegativeBalancedResidue_eq_sub {n a : ℤ} (h : n ≤ 2 * a) :
    leastNonnegativeBalancedResidue n a = a - n :=
  sorry

/-- The correction preserves the residue class: `leastNonnegativeBalancedResidue n a` is
congruent to `a` modulo `n`. -/
theorem leastNonnegativeBalancedResidue_modEq (n a : ℤ) :
    leastNonnegativeBalancedResidue n a ≡ a [ZMOD n] :=
  sorry

/-- The correction of a least-nonnegative residue lies in the balanced lower half:
`-n ≤ 2 * leastNonnegativeBalancedResidue n a`. -/
theorem leastNonnegativeBalancedResidue_le_neg_div_two {n a : ℤ} (hn : 0 < n) (ha0 : 0 ≤ a)
    (hau : a < n) : -n ≤ 2 * leastNonnegativeBalancedResidue n a :=
  sorry

/-- The correction of a least-nonnegative residue lies in the balanced upper half:
`2 * leastNonnegativeBalancedResidue n a < n`. -/
theorem leastNonnegativeBalancedResidue_lt_div_two {n a : ℤ} (hn : 0 < n) (ha0 : 0 ≤ a)
    (hau : a < n) : 2 * leastNonnegativeBalancedResidue n a < n :=
  sorry

/-- The correction agrees with mathlib's balanced representative `Int.bmod` at modulus `N : ℕ` on
the range `0 ≤ a < N`. -/
theorem leastNonnegativeBalancedResidue_eq_bmod {N : ℕ} (hN : 0 < N) {a : ℤ} (ha0 : 0 ≤ a)
    (hau : a < (N : ℤ)) :
    leastNonnegativeBalancedResidue (N : ℤ) a = a.bmod N :=
  sorry

end Ch4

end
