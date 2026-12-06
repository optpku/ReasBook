/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Units

/-!
# Theorem 2.7.4: the order of an integer power

Source (Shoup, §2.7, printed as Theorem 2.15): if `α ∈ Z_n^*` has multiplicative order `k`, then
for every `m ∈ ℤ` the multiplicative order of `α ^ m` is `k / gcd (m, k)`.

Translation dictionary: `Z_n^*` is the unit group `(ZMod n)ˣ`, the multiplicative order is
`orderOf`, and `k` is `orderOf α`. For `m : ℤ` the source gcd `gcd (m, k)` is represented as
`Nat.gcd m.natAbs (orderOf α)` (cf. `Int.gcd_def`).
-/

public section

/-- Theorem 2.7.4: for a unit `α` of the residue ring `ZMod n` (an element of `Z_n^*`) and any
integer `m`, the multiplicative order of `α ^ m` is `orderOf α / gcd (m, orderOf α)`, where for
`m : ℤ` the gcd is `Nat.gcd m.natAbs (orderOf α)`. -/
theorem ZMod.Units.orderOf_zpow (n : ℕ) (α : (ZMod n)ˣ) (m : ℤ) :
    orderOf (α ^ m) = orderOf α / Nat.gcd m.natAbs (orderOf α) := by
      cases m with
      | ofNat k =>
        simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast, Nat.gcd_comm] using
          (orderOf_pow (n := k) α)
      | negSucc k =>
        rw [Int.negSucc_eq, zpow_neg, orderOf_inv, Int.natAbs_neg]
        have hk : (↑k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by norm_num
        rw [hk, zpow_natCast, Int.natAbs_natCast, Nat.gcd_comm]
        exact orderOf_pow α

/-
Canonical anchors: `orderOf_pow` is the natural-exponent owner in a finite cancellative monoid.
-/
#check (orderOf_pow : ∀ {G : Type} [LeftCancelMonoid G] [Finite G] {n : ℕ} (x : G),
  orderOf (x ^ n) = orderOf x / Nat.gcd (orderOf x) n)
#check (Int.gcd_def : ∀ (i j : ℤ), Int.gcd i j = Nat.gcd i.natAbs j.natAbs)
