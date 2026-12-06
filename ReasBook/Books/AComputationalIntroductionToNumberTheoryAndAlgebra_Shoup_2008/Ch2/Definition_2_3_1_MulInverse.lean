/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic

/-!
# Multiplicative inverses modulo `n`

Foundation for Definition 2.3.1. For integers `a z n`, the predicate `Int.ModEq.IsMulInverse a z n`
means `a * z ≡ 1 [ZMOD n]`. The accompanying API exposes its defining congruence, the residue-ring
form, symmetry, invariance under congruence of the first factor, uniqueness modulo `n`, and the
coprimality existence criterion.
-/

public section

open Int

namespace Int.ModEq

/-- For integers `a z n`, `z` is a multiplicative inverse of `a` modulo `n` when
`a * z ≡ 1 [ZMOD n]`. -/
def IsMulInverse (a z n : ℤ) : Prop :=
  a * z ≡ 1 [ZMOD n]

/-- The defining congruence of `IsMulInverse a z n`, namely `a * z ≡ 1 [ZMOD n]`. -/
theorem isMulInverse_iff {a z n : ℤ} : IsMulInverse a z n ↔ a * z ≡ 1 [ZMOD n] :=
  sorry

/-- The residue-ring characterization: `z` is a multiplicative inverse of `a` modulo `n` exactly
when the residue classes of `a` and `z` multiply to `1` in `ZMod n`. -/
theorem isMulInverse_iff_zmod {a z : ℤ} (n : ℕ) :
    IsMulInverse a z (n : ℤ) ↔ (a : ZMod n) * (z : ZMod n) = 1 :=
  sorry

/-- Multiplicative inversion modulo `n` is symmetric in the two factors: if `z` is an inverse of
`a` modulo `n`, then `a` is an inverse of `z` modulo `n`. -/
theorem isMulInverse_symmetric {a z n : ℤ} (h : IsMulInverse a z n) :
    IsMulInverse z a n :=
  sorry

/-- Multiplicative inversion modulo `n` depends only on the first factor modulo `n`: if
`a ≡ a' [ZMOD n]`, then `z` is an inverse of `a` modulo `n` if and only if it is an inverse of
`a'` modulo `n`. -/
theorem isMulInverse_congr_left_iff {a a' z n : ℤ} (ha : a ≡ a' [ZMOD n]) :
    IsMulInverse a z n ↔ IsMulInverse a' z n :=
  sorry

/-- If `n > 0`, the multiplicative inverse of `a` modulo `n`, when it exists, is unique modulo
`n`: two inverses `z` and `z'` satisfy `z ≡ z' [ZMOD n]`. -/
theorem eq_of_isMulInverse {a z z' n : ℤ} (hn : 0 < n)
    (hz : IsMulInverse a z n) (hz' : IsMulInverse a z' n) : z ≡ z' [ZMOD n] :=
  sorry

/-- Existence criterion: for `n > 0`, `a` has a multiplicative inverse modulo `n` if and only if
`Int.gcd a n = 1`. -/
theorem exists_isMulInverse_iff_gcd_eq_one {a : ℤ} {n : ℕ} (hn : 0 < n) :
    (∃ z : ℤ, IsMulInverse a z (n : ℤ)) ↔ Int.gcd a n = 1 :=
  sorry

/-- The inverse of `a` modulo `N` in the canonical representative set `{0, …, N - 1}`, obtained as
`(a : ZMod N)⁻¹` read off through `ZMod.val`. -/
def invValue (N : ℕ) [NeZero N] (a : ℤ) : ℤ :=
  ((a : ZMod N)⁻¹).val

/-- The canonical representative `invValue N a` lies in `{0, …, N - 1}`. -/
theorem invValue_nonneg_lt (N : ℕ) [NeZero N] (a : ℤ) :
    0 ≤ invValue N a ∧ invValue N a < N :=
  sorry

/-- If `Int.gcd a N = 1`, then the canonical representative `invValue N a` is a multiplicative
inverse of `a` modulo `N`. -/
theorem isMulInverse_invValue {a : ℤ} (N : ℕ) [NeZero N] (hcop : Int.gcd a N = 1) :
    IsMulInverse a (invValue N a) (N : ℤ) :=
  sorry

end Int.ModEq

end
