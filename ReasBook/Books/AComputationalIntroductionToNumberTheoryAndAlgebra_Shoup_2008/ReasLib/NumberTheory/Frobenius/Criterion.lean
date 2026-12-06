/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.GCD.Basic

/-!
# The two-generator Frobenius criterion

For coprime natural numbers `a` and `b`, every natural number `c` with
`(a - 1) * (b - 1) ≤ c` is a non-negative integer combination `a * s + b * t`.
-/

@[expose] public section

namespace Nat

/-- If `a` and `b` are coprime and `(a - 1) * (b - 1) ≤ c`, then `c` is a non-negative
combination `c = a * s + b * t` of `a` and `b`. -/
theorem exists_add_mul_eq_of_gcd_eq_one_of_mul_pred_le (a b c : ℕ) (hcop : a.Coprime b)
    (hc : (a - 1) * (b - 1) ≤ c) : ∃ s t : ℕ, a * s + b * t = c := sorry

end Nat

end
