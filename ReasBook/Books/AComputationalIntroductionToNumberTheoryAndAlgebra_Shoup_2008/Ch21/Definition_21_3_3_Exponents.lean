/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic


/-!
# The positive exponent set `Z^(r)` of Definition 21.3.3

Shoup, Section 21.2.2, lets `Z^(r)` be the set of all positive integers `k` with `gcd(r, k) = 1`.
The repository's formal exponent superset is `PowAction.Z r = {k : ℕ | r.Coprime k}`, which also
contains `0`; `PowAction.PosZ r` is its positive part and is the source set.
-/

public section

namespace PowAction

/-- The source exponent set `Z^(r)`: the positive integers `k` with `gcd(r, k) = 1`, formalized as
the positive part of the formal superset `PowAction.Z r` where `PowAction.Z r = {k | r.Coprime k}`. -/
def Z (r : ℕ) : Set ℕ := {k : ℕ | r.Coprime k}

/-- The source exponent set `Z^(r)`: the positive integers `k` with `gcd(r, k) = 1`, formalized as
the positive part of the formal superset `PowAction.Z r`. -/
def PosZ (r : ℕ) : Set ℕ := {k : ℕ | k ∈ PowAction.Z r ∧ 0 < k}

/-- Membership normal form: `k ∈ Z^(r)` iff `gcd(r, k) = 1` and `k` is positive. -/
theorem mem_PosZ_iff (r k : ℕ) : k ∈ PosZ r ↔ r.Coprime k ∧ 0 < k := sorry

/-- Bridge to the existing owner: `Z^(r)` is the intersection of `PowAction.Z r` with the
positive integers. -/
theorem PosZ_eq_inter (r : ℕ) : PosZ r = PowAction.Z r ∩ {k : ℕ | 0 < k} := sorry

namespace PosZ

/-- Multiplicativity of `Z^(r)`, first clause: `1 ∈ Z^(r)`. -/
theorem one_mem (r : ℕ) : (1 : ℕ) ∈ PosZ r := sorry

/-- Multiplicativity of `Z^(r)`, second clause: `k * k' ∈ Z^(r)` for `k, k' ∈ Z^(r)`. -/
theorem mul_mem {r k k' : ℕ} (hk : k ∈ PosZ r) (hk' : k' ∈ PosZ r) : k * k' ∈ PosZ r := sorry

end PosZ

end PowAction

end
