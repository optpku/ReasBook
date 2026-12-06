/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Int.Basic

/-!
# Theorem 19.1.3: divisibility criterion for `a ^ n - 1`

For an integer `a ≥ 2` and positive integers `k, ℓ`, the integer
`a ^ k - 1` divides `a ^ ℓ - 1` exactly when `k` divides `ℓ`.
-/

public section

/-- Theorem 19.1.3. Let `a ≥ 2` be an integer and let `k, ℓ` be positive
integers. Then `a ^ k - 1` divides `a ^ ℓ - 1` if and only if `k` divides `ℓ`. -/
theorem Int.pow_sub_one_dvd_pow_sub_one_iff_dvd (a : ℤ) (ha : 2 ≤ a) (k ℓ : ℕ)
    (hk : 0 < k) (hℓ : 0 < ℓ) :
    a ^ k - 1 ∣ a ^ ℓ - 1 ↔ k ∣ ℓ := by
      constructor
      · intro h
        apply Nat.dvd_iff_mod_eq_zero.mpr
        by_contra hn
        have ha' : 1 < a := by omega
        have hkℓ : k ∣ k * (ℓ / k) := ⟨ℓ / k, rfl⟩
        have hp : a ^ ℓ = a ^ (k * (ℓ / k)) * a ^ (ℓ % k) := by
          exact (congrArg (fun n : ℕ ↦ a ^ n) (Nat.div_add_mod ℓ k).symm).trans (pow_add _ _ _)
        have hmul : a ^ k - 1 ∣ (a ^ (k * (ℓ / k)) - 1) * a ^ (ℓ % k) :=
          dvd_mul_of_dvd_left (dvd_pow_sub_one_of_dvd hkℓ)
        have hrem := dvd_sub h hmul
        have subtractProducts (x y : ℤ) : x * y - 1 - (x - 1) * y = y - 1 := by
          rw [sub_mul, one_mul, sub_right_comm (x * y) 1, sub_sub_cancel]
        rw [hp, subtractProducts] at hrem
        have hposPow : 1 < a ^ (ℓ % k) := by
          simpa only [pow_zero] using (Int.pow_lt_pow_of_lt ha' (Nat.pos_of_ne_zero hn))
        have hltPow : a ^ (ℓ % k) < a ^ k := Int.pow_lt_pow_of_lt ha' (Nat.mod_lt ℓ hk)
        have hpos : 0 < a ^ (ℓ % k) - 1 := by omega
        have hle := Int.le_of_dvd hpos hrem
        omega
      · exact dvd_pow_sub_one_of_dvd

/-- Forward direction of the divisibility criterion: in any ring, if `k ∣ ℓ`
then `a ^ k - 1 ∣ a ^ ℓ - 1`; here specialized to `ℤ`. -/
theorem Int.pow_sub_one_dvd_pow_sub_one_of_dvd (a : ℤ) {k ℓ : ℕ} (h : k ∣ ℓ) :
    a ^ k - 1 ∣ a ^ ℓ - 1 := by
      exact dvd_pow_sub_one_of_dvd h
