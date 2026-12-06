/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Theorem 2.7.1: powers of a unit modulo `n`

Source (Shoup, §2.7). Let `n` be a positive integer and let `α` be an element of `Z*_n` of
multiplicative order `k`. Then for every `i ∈ ℤ`, `α ^ i = 1` if and only if `k` divides `i`.
More generally, for all `i, j ∈ ℤ`, `α ^ i = α ^ j` if and only if `i ≡ j (mod k)`.

The unit group `Z*_n` is `(ZMod n)ˣ`, the multiplicative order is `orderOf α`, and integer
congruence is `Int.ModEq`, written `i ≡ j [ZMOD k]`. Both clauses are thin specializations of
mathlib's canonical criteria `zpow_eq_one_iff_modEq` and `zpow_eq_zpow_iff_modEq`.
-/

public section

/-- Theorem 2.7.1 (1): let `n` be a positive integer and let `α` be a unit modulo `n` whose
multiplicative order is `k`. Then for every `i ∈ ℤ`, `α ^ i = 1` if and only if `k` divides `i`. -/
theorem zpow_eq_one_iff_orderOf_dvd {n k : ℕ} (α : (ZMod n)ˣ) (hn : 0 < n)
    (hk : orderOf α = k) (i : ℤ) : α ^ i = 1 ↔ (k : ℤ) ∣ i := by
  simpa only [hk, Int.modEq_zero_iff_dvd] using (zpow_eq_one_iff_modEq (x := α) (n := i))

/-- Theorem 2.7.1 (2): let `n` be a positive integer and let `α` be a unit modulo `n` whose
multiplicative order is `k`. Then for all `i j ∈ ℤ`, `α ^ i = α ^ j` if and only if
`i ≡ j (mod k)`. -/
theorem zpow_eq_zpow_iff_modEq_orderOf {n k : ℕ} (α : (ZMod n)ˣ) (hn : 0 < n)
    (hk : orderOf α = k) (i j : ℤ) : α ^ i = α ^ j ↔ i ≡ j [ZMOD (k : ℤ)] := by
  simpa only [hk] using (zpow_eq_zpow_iff_modEq (x := α) (m := i) (n := j))

end
