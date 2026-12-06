/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Multiplicity

/-!
# Lifting congruences to `p`-th powers

If two integers are congruent modulo `p ^ e`, then their `p`-th powers are congruent modulo
`p ^ (e + 1)`. This is stated both in integer-divisibility form and for residue classes.
-/

namespace PowCongruence

public section

/-- If `p ^ e ∣ b - a`, then `p ^ (e + 1) ∣ b ^ p - a ^ p`. -/
theorem pow_dvd_pow_sub_pow (p e : ℕ) (a b : ℤ) (he : 1 ≤ e)
    (h : (p : ℤ) ^ e ∣ b - a) : (p : ℤ) ^ (e + 1) ∣ b ^ p - a ^ p :=
  by
    obtain ⟨k, hk⟩ := h
    let q : ℤ := (p : ℤ) ^ e
    have hba : b = a + q * k := by
      change b - a = q * k at hk
      omega
    have hsq : (p : ℤ) ^ (e + 1) ∣ (q * k) ^ 2 := by
      dsimp [q]
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have hlin : (p : ℤ) ^ (e + 1) ∣ a ^ (p - 1) * (q * k) * (p : ℤ) := by
      refine ⟨a ^ (p - 1) * k, ?_⟩
      dsimp [q]
      rw [pow_succ (p : ℤ) e]
      ring
    have hmain := dvd_add (hsq.trans (sq_dvd_add_pow_sub_sub (q * k) a p)) hlin
    rw [hba]
    have hcalc : (a + q * k) ^ p - a ^ p =
        ((a + q * k) ^ p - a ^ (p - 1) * (q * k) * (p : ℤ) - a ^ p) + a ^ (p - 1) * (q * k) * (p : ℤ) := by
      ring
    rw [hcalc]
    exact hmain

/-- If `a` and `b` have the same residue class modulo `p ^ e`, then their `p`-th powers have the
same residue class modulo `p ^ (e + 1)`. -/
theorem cast_pow_eq_of_cast_eq (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (a b : ℤ)
    (h : (a : ZMod (p ^ e)) = (b : ZMod (p ^ e))) :
    ((a : ZMod (p ^ (e + 1))) ^ p) = ((b : ZMod (p ^ (e + 1))) ^ p) :=
  by
    have hd : (p : ℤ) ^ e ∣ b - a := by
      simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub a b (p ^ e)).mp h
    have hnext := pow_dvd_pow_sub_pow p e a b he hd
    rw [← Int.cast_pow, ← Int.cast_pow, ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa only [Nat.cast_pow] using hnext

end

end PowCongruence
