/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.GCD.Basic

/-!
# The one-step recurrence of the basic Euclidean algorithm

Source (Shoup, §4.1). For integers `a ≥ b ≥ 0` the basic Euclidean algorithm writes
`a = q b + r` with `0 ≤ r < b` by division with remainder. This module owns the explicit
computation of that step in `Nat`, together with the canonical gcd recurrence
`Nat.gcd a b = Nat.gcd b (a % b)` for `b > 0`, the invariant on which the sequence of
Theorem 4.1.1 is built.
-/

@[expose] public section

namespace Nat

/-- The remainder `r` in the Euclidean step `a = q * b + r`, i.e. `a % b`. -/
def euclidRemainder (a b : ℕ) : ℕ :=
  a % b

/-- The quotient `q` in the Euclidean step `a = q * b + r`, i.e. `a / b`. -/
def euclidQuotient (a b : ℕ) : ℕ :=
  a / b

/-- Defining property of `euclidRemainder`: it is the remainder of division of `a` by `b`. -/
theorem euclidRemainder_def (a b : ℕ) : euclidRemainder a b = a % b :=
  rfl

/-- Defining property of `euclidQuotient`: it is the quotient of division of `a` by `b`. -/
theorem euclidQuotient_def (a b : ℕ) : euclidQuotient a b = a / b :=
  rfl

/-- The division-with-remainder identity `a = q * b + r` of the Euclidean step, with the explicit
quotient `euclidQuotient a b` and remainder `euclidRemainder a b`. -/
theorem euclidQuotient_mul_add_remainder (a b : ℕ) :
    euclidQuotient a b * b + euclidRemainder a b = a :=
  by
    change a / b * b + a % b = a
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div a b

/-- In the Euclidean step `a = q * b + r` with `0 < b`, the remainder is smaller than `b`. -/
theorem euclidRemainder_lt (a b : ℕ) (hb : 0 < b) : euclidRemainder a b < b :=
  by
    exact Nat.mod_lt a hb

/-- The gcd recurrence of the basic Euclidean algorithm: for `b > 0`,
`gcd a b = gcd (a % b) b`, i.e. the canonical `Nat.gcd_rec` with its two arguments swapped. This
is the invariant along the remainder sequence of Theorem 4.1.1; it is the thin companion of the
canonical recursion, not a new formulation owner. -/
theorem gcd_eq_gcd_rem (a b : ℕ) (hb : 0 < b) : gcd a b = gcd (a % b) b :=
  (Nat.gcd_comm a b).trans (Nat.gcd_rec b a)

/-- The canonical recursion orientation of `gcd_eq_gcd_rem`: `gcd m n = gcd (n % m) m` for
`0 < m`, agreeing with `Nat.gcd_rec`. -/
theorem gcd_rec' (m n : ℕ) (hm : 0 < m) : gcd m n = gcd (n % m) m :=
  Nat.gcd_rec m n

/-- One Euclid step preserves the gcd: `gcd a b = gcd (euclidRemainder a b) b` for `b > 0`. -/
theorem gcd_eq_gcd_euclidRemainder (a b : ℕ) (hb : 0 < b) :
    gcd a b = gcd (euclidRemainder a b) b :=
  by
    change Nat.gcd a b = Nat.gcd (a % b) b
    exact (Nat.gcd_comm a b).trans (Nat.gcd_rec b a)

/-- The explicit quotient/remainder identity of one Euclidean step, as a companion of
`euclidQuotient_mul_add_remainder`. -/
theorem euclidRemainder_add (a b : ℕ) :
    euclidRemainder a b + euclidQuotient a b * b = a :=
  by
    simpa only [euclidRemainder, euclidQuotient, Nat.mul_comm] using (Nat.mod_add_div a b)

end Nat
