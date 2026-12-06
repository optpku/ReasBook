/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Choose.Dvd

/-!
# Divisibility of a prime's interior binomial coefficients

For a prime `p` and an integer `k` with `0 < k < p`, the binomial coefficient `p.choose k` is
divisible by `p`. Equivalently, every coefficient `(p choose k) = p! / (k! * (p - k)!)` in the
interior of the `p`-th row of Pascal's triangle is a multiple of `p`.

The source's hypothesis is the positivity condition `0 < k`; the canonical mathlib lemma
`Nat.Prime.dvd_choose_self` states the same divisibility with the equivalent hypothesis `k ≠ 0`,
and the companion characterization below records that, for `k < p`, the divisibility holds exactly
on the positive range.
-/

@[expose] public section

namespace Nat

namespace Prime

/-- For a prime `p` and an integer `k` with `0 < k < p`, the binomial coefficient `p.choose k` is
divisible by `p`. -/
theorem dvd_choose_self_of_pos {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k < p) :
    p ∣ p.choose k :=
  sorry

/-- For a prime `p` and an integer `k` with `k < p`, the binomial coefficient `p.choose k` is
divisible by `p` exactly when `k` is positive. -/
theorem dvd_choose_self_iff_pos {p k : ℕ} (hp : p.Prime) (hkp : k < p) :
    (p ∣ p.choose k) ↔ 0 < k :=
  sorry

end Prime

end Nat
