/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# Remark 21.4.3: shape of the binomial coefficient sequence

Source (Shoup, Remark 21.4.3): for fixed `n`, the binomial coefficient `k ↦ n.choose k` is
increasing for `k < (n - 1) / 2`, decreasing for `(n - 1) / 2 < k < n`, and symmetric about
`k = n / 2`.

In `ℕ` the left half bound `k < (n - 1) / 2` is `k < n / 2`, which is also the binder shape of
Mathlib's `Nat.choose_le_succ_of_lt_half_left`. The two monotonicity clauses are genuine source
statements without a strict Mathlib counterpart, so they are stated as thin one-step bridges;
the symmetry clause is exactly `Nat.choose_symm` and enters as a labeled canonical `#check`.
-/

@[expose] public section

namespace Nat

/-- Remark 21.4.3 (1): for `k < n / 2` the binomial coefficients strictly increase from `k` to
`k + 1`, i.e. `n.choose k < n.choose (k + 1)`. -/
theorem choose_lt_succ_of_lt_half (n k : ℕ) (h : k < n / 2) : n.choose k < n.choose (k + 1) :=
  sorry

/-- Remark 21.4.3 (2): for `n / 2 < k < n` the binomial coefficients strictly decrease from
`k` to `k + 1`, i.e. `n.choose (k + 1) < n.choose k`. -/
theorem choose_lt_of_half_lt (n k : ℕ) (h : n / 2 < k) (hk : k < n) :
    n.choose (k + 1) < n.choose k :=
  sorry

/-- Strict decrease begins after the real midpoint (n−1)/2. -/
theorem choose_lt_succ_iff_source (n k : ℕ) (hk : k < n) :
    n.choose k < n.choose (k+1) ↔ 2*k+1 < n := by sorry
theorem choose_succ_lt_iff_source (n k : ℕ) (hk : k < n) :
    n.choose (k+1) < n.choose k ↔ n < 2*k+1 := by sorry
end Nat

/-
Remark 21.4.3 (3): the binomial coefficient sequence is symmetric about `k = n / 2`; for
`0 ≤ k ≤ n` one has `n.choose k = n.choose (n - k)`. This is Mathlib's `Nat.choose_symm`.
-/
#check (Nat.choose_symm : ∀ {n k : ℕ}, k ≤ n → n.choose (n - k) = n.choose k)
