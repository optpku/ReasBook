/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Elements whose order is a prime power

For an element `a` of an additive commutative group, the source condition that a prime power
`p ^ e` is the least power of `p` annihilating `a` — that is `p ^ e • a = 0` while
`p ^ (e - 1) • a ≠ 0` — forces the additive order of `a` to be exactly `p ^ e`. This is the
`e`-indexed form of the assertion, matching the source's exponent convention: the exponent enters
as the minimal annihilating power rather than as one plus the largest non-annihilating power.

The main statements are the direct implication from the two annihilator conditions, the
characterization reading the order off the minimal annihilator, and the `e = 1` boundary case in
which `p • a = 0` and `a ≠ 0` give `addOrderOf a = p`.
-/

public section

universe u

namespace AddOrderOf

/-- If `p` is a prime and `e ≥ 1`, and the least power of `p` annihilating an element `a` of an
additive commutative group is `p ^ e` — that is, `p ^ e • a = 0` while `p ^ (e - 1) • a ≠ 0` —
then `addOrderOf a = p ^ e`. -/
theorem eq_prime_pow_of_prime_nsmul_eq_zero {G : Type u} [AddCommGroup G] {a : G} {p e : ℕ}
    (hp : Nat.Prime p) (he : 1 ≤ e) (hzero : p ^ e • a = 0) (hne : p ^ (e - 1) • a ≠ 0) :
    addOrderOf a = p ^ e :=
  by
    obtain ⟨k, hk, horder⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero)
    have hke : k = e := by
      by_contra hh
      have hle : k ≤ e - 1 := by omega
      apply hne
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (horder.symm ▸ Nat.pow_dvd_pow p hle)
    simpa only [hke] using horder

/-- For a prime `p` and `e ≥ 1`, the additive order of `a` equals `p ^ e` exactly when `p ^ e` is
the minimal power of `p` annihilating `a`, i.e. `p ^ e • a = 0` and `p ^ (e - 1) • a ≠ 0`. -/
theorem eq_prime_pow_iff_prime_nsmul_eq_zero {G : Type u} [AddCommGroup G] {a : G} {p e : ℕ}
    (hp : Nat.Prime p) (he : 1 ≤ e) :
    addOrderOf a = p ^ e ↔ p ^ e • a = 0 ∧ p ^ (e - 1) • a ≠ 0 :=
  sorry

/-- If `p` is a prime, `p • a = 0` and `a ≠ 0`, then `addOrderOf a = p`: the `e = 1` case of the
minimal prime-power annihilator statement. -/
theorem eq_prime_of_prime_nsmul_eq_zero {G : Type u} [AddCommGroup G] {a : G} {p : ℕ}
    (hp : Nat.Prime p) (hzero : p • a = 0) (hne : a ≠ 0) :
    addOrderOf a = p :=
  sorry

end AddOrderOf

end
