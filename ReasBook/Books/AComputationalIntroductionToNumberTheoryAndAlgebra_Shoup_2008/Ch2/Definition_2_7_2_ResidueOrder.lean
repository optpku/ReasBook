/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Residue-level multiplicative order (Definition 2.7.2)

Reusable foundation for Definition 2.7.2 and its consumers (Definition 2.7.3, Remark 2.7.3,
Example 2.7.1): the multiplicative order of a unit residue `a : ZMod n` is the order of the unit
`IsUnit.unit ha : (ZMod n)ˣ` it determines.
-/

public section

/-- Definition 2.7.2, residue form: the multiplicative order of a unit residue `a : ZMod n` (the
formal reading of `gcd(a, n) = 1`), namely `residueOrder n a ha = orderOf (IsUnit.unit ha)`. -/
noncomputable def residueOrder (n : ℕ) (a : ZMod n) (ha : IsUnit a) : ℕ :=
  orderOf (IsUnit.unit ha)

/-- Normal form for `residueOrder`: it is the multiplicative order of the unit determined by
`ha : IsUnit a`. -/
theorem residueOrder_def (n : ℕ) (a : ZMod n) (ha : IsUnit a) :
    residueOrder n a ha = orderOf (IsUnit.unit ha) :=
  sorry

/-- For a unit residue `a : ZMod n` and a positive integer `k`, the multiplicative order of `a`
modulo `n` equals `k` if and only if `a ^ k = 1`, i.e. `a ^ k ≡ 1 (mod n)`, and no positive
`m < k` satisfies `a ^ m = 1`. -/
theorem residueOrder_eq_iff (n k : ℕ) (a : ZMod n) (ha : IsUnit a) (hk : 0 < k) :
    residueOrder n a ha = k ↔ a ^ k = 1 ∧ ∀ m, m < k → 0 < m → a ^ m ≠ 1 :=
  sorry
