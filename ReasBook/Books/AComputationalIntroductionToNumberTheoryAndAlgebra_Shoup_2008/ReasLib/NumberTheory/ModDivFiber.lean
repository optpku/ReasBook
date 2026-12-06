/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Fibers of the high block of a residue modulo a divisor

For natural numbers `n` and `q` and integers `a`, `b`, `c`, the high block of `a * z + b` modulo
`n` is the integer `⌊(((a * z + b) mod n) / q)⌋`, where the residue is the least nonnegative one
(`Int.emod`) and the division is integer floor division. This file defines the finite set of
`z ∈ {0, …, n - 1}` whose high block equals `c`, its cardinality, and proves that for
`n = p^(2 * e)` and `q = p^e` this cardinality is `p^e` whenever `p` is prime, `e > 0`,
`0 ≤ c < p^e`, and `p^(e + 1) ∤ a`.

The residue hypothesis `a ≢ 0 (mod p^(e + 1))` is stated as `¬ (p : ℤ)^(e + 1) ∣ a`, related to
the congruence language by `Int.modEq_zero_iff_dvd`.
-/

@[expose] public section

namespace Nat

/-- The fiber of the high-block map: the set of `z ∈ {0, …, n - 1}` such that the high block
`⌊(((a * z + b) mod n) / q)⌋` equals `c`. Here `a * z + b` is taken modulo `n` in `[0, n)` via
`Int.emod` and divided by `q` using `Int` floor division. -/
def modDivFiber (n q : ℕ) (a b c : ℤ) : Finset ℕ :=
  (Finset.range n).filter (fun z ↦ ((a * (z : ℤ) + b) % (n : ℤ)) / (q : ℤ) = c)

/-- Membership specification for `Nat.modDivFiber`: `z` is counted exactly when `z < n` and the
high block `⌊(((a * z + b) mod n) / q)⌋` equals `c`. -/
theorem mem_modDivFiber {n q : ℕ} {a b c : ℤ} {z : ℕ} :
    z ∈ modDivFiber n q a b c ↔ z < n ∧ ((a * (z : ℤ) + b) % (n : ℤ)) / (q : ℤ) = c :=
  sorry

/-- The number of `z ∈ {0, …, n - 1}` whose high block `⌊(((a * z + b) mod n) / q)⌋` equals `c`,
i.e. the cardinality of `Nat.modDivFiber`. -/
def modDivFiberCount (n q : ℕ) (a b c : ℤ) : ℕ :=
  (modDivFiber n q a b c).card

/-- The cardinality `Nat.modDivFiberCount` is the canonical `Nat.count` of the high-block predicate
over `[0, n)`, i.e. the number of `z < n` at which `⌊(((a * z + b) mod n) / q)⌋ = c` holds. -/
theorem modDivFiberCount_eq_count (n q : ℕ) (a b c : ℤ) :
    modDivFiberCount n q a b c =
      Nat.count (fun z ↦ ((a * (z : ℤ) + b) % (n : ℤ)) / (q : ℤ) = c) n :=
  sorry

/-- For a prime `p`, `e > 0`, integers `a`, `b`, `c` with `p^(e + 1) ∤ a` and `0 ≤ c < p^e`, the
number of `z ∈ {0, …, p^(2 * e) - 1}` with `⌊(((a * z + b) mod p^(2 * e)) / p^e)⌋ = c` equals
`p^e`, i.e. `Nat.modDivFiberCount (p^(2 * e)) (p^e) a b c = p^e`. -/
theorem modDivFiberCount_eq_primePow (p e : ℕ) (a b c : ℤ) (hp : p.Prime) (he : 0 < e)
    (hc0 : 0 ≤ c) (ha : ¬ (p : ℤ) ^ (e + 1) ∣ a) (hc : c < (p : ℤ) ^ e) :
    modDivFiberCount (p ^ (2 * e)) (p ^ e) a b c = p ^ e :=
  sorry

end Nat
