/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Int.Basic
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch19.Theorem_19_1_2

public section

universe u

open Polynomial

namespace Polynomial

/-- Theorem 19.1.4. Let `a ≥ 2` be an integer, let `k, ℓ` be positive integers,
and let `F` be a field. Then `X ^ (a ^ k) - X` divides `X ^ (a ^ ℓ) - X` in
`F[X]` if and only if `k` divides `ℓ`. -/
theorem X_pow_pow_sub_self_dvd_iff_dvd {F : Type u} [Field F] (a : ℤ) (ha : 2 ≤ a)
    (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) :
    (X ^ (a.toNat ^ k) - X : F[X]) ∣ X ^ (a.toNat ^ ℓ) - X ↔ k ∣ ℓ := by
      have hbase : 1 < a.toNat := by omega
      have hpow (n : ℕ) (hn : 0 < n) : 1 < a.toNat ^ n := by
        simpa only [pow_zero] using (Nat.pow_lt_pow_iff_right hbase).2 hn
      have hfactor (n : ℕ) (hn : 0 < n) : (X ^ (a.toNat ^ n) - X : F[X]) =
          X * (X ^ (a.toNat ^ n - 1) - 1) := by
        have hs : a.toNat ^ n = (a.toNat ^ n - 1) + 1 := by
          exact (Nat.sub_add_cancel (hpow n hn).le).symm
        rw [mul_sub, mul_one, ← pow_succ', ← hs]
      have hkp : 0 < a.toNat ^ k - 1 := by
        have := hpow k hk
        omega
      have hℓp : 0 < a.toNat ^ ℓ - 1 := by
        have := hpow ℓ hℓ
        omega
      rw [hfactor k hk, hfactor ℓ hℓ, mul_dvd_mul_iff_left Polynomial.X_ne_zero,
        Polynomial.X_pow_sub_one_dvd_iff_dvd _ _ hkp hℓp]
      let b : ℤ := (a.toNat : ℤ)
      have hb : 1 < b := by omega
      have hdvd : (a.toNat ^ k - 1 ∣ a.toNat ^ ℓ - 1) ↔ (b ^ k - 1 ∣ b ^ ℓ - 1) := by
        have hk' := (hpow k hk).le
        have hℓ' := (hpow ℓ hℓ).le
        rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hk', Int.ofNat_sub hℓ']
        simp only [b, Nat.cast_pow, Nat.cast_one]
      rw [hdvd]
      constructor
      · intro h
        apply Nat.dvd_of_mod_eq_zero
        by_contra hm
        have hrem : b ^ k - 1 ∣ b ^ (ℓ % k) - 1 := by
          have hq : b ^ k - 1 ∣ b ^ (k * (ℓ / k)) - 1 := dvd_pow_sub_one_of_dvd ⟨ℓ / k, rfl⟩
          have hp : b ^ ℓ = b ^ (k * (ℓ / k)) * b ^ (ℓ % k) :=
            (congrArg (fun i : ℕ ↦ b ^ i) (Nat.div_add_mod ℓ k).symm).trans (pow_add _ _ _)
          have hd := dvd_sub h (dvd_mul_of_dvd_left hq (b ^ (ℓ % k)))
          rwa [hp, sub_mul, one_mul, sub_sub_sub_cancel_left] at hd
        have hpos : 1 < b ^ (ℓ % k) := by
          simpa only [pow_zero] using Int.pow_lt_pow_of_lt hb (Nat.pos_of_ne_zero hm)
        have hlt := Int.pow_lt_pow_of_lt hb (Nat.mod_lt ℓ hk)
        have hle := Int.le_of_dvd (show 0 < b ^ (ℓ % k) - 1 by omega) hrem
        omega
      · exact dvd_pow_sub_one_of_dvd

/-- Forward direction: if `k ∣ ℓ`, then `X ^ (a ^ k) - X` divides
`X ^ (a ^ ℓ) - X` in `F[X]`. -/
theorem X_pow_pow_sub_self_dvd_of_dvd {F : Type u} [Field F] (a : ℤ) {k ℓ : ℕ}
    (ha : 2 ≤ a) (hk : 0 < k) (hℓ : 0 < ℓ) (h : k ∣ ℓ) :
    (X ^ (a.toNat ^ k) - X : F[X]) ∣ X ^ (a.toNat ^ ℓ) - X := by
      rcases h with ⟨m, rfl⟩
      clear ha hk hℓ
      rw [pow_mul]
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, pow_mul]
          simpa only [sub_add_sub_cancel] using
            dvd_add
              (ih.trans (sub_dvd_pow_sub_pow (X ^ ((a.toNat ^ k) ^ m) : F[X]) X (a.toNat ^ k)))
              (dvd_refl (X ^ (a.toNat ^ k) - X : F[X]))

end Polynomial
