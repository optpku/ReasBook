/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Theorem 19.1.2: divisibility of `X ^ n - 1` in a field

Over a field `F`, the polynomial `X ^ k - 1` divides `X ^ ℓ - 1` in `F[X]`
exactly when `k` divides `ℓ`.
-/

public section

universe u

open Polynomial

namespace Polynomial

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 527.
 -/
theorem X_pow_sub_one_dvd_iff_dvd {F : Type u} [Field F] (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) :
    (X ^ k - 1 : F[X]) ∣ X ^ ℓ - 1 ↔ k ∣ ℓ := by
      constructor
      · intro h
        apply Nat.dvd_of_mod_eq_zero
        by_contra hm
        have hr : 0 < ℓ % k := Nat.pos_of_ne_zero hm
        have hL := Nat.div_add_mod ℓ k
        have hMul : (X ^ k - 1 : F[X]) ∣ X ^ (k * (ℓ / k)) - 1 := by
          simpa only [pow_mul] using sub_one_dvd_pow_sub_one (X ^ k : F[X]) (ℓ / k)
        have hRest : (X ^ k - 1 : F[X]) ∣ X ^ (ℓ % k) - 1 := by
          have hp : (X ^ ℓ : F[X]) = X ^ (k * (ℓ / k)) * X ^ (ℓ % k) :=
            (congrArg (fun i : ℕ ↦ (X : F[X]) ^ i) hL.symm).trans (pow_add _ _ _)
          have hd := dvd_sub h (dvd_mul_of_dvd_left hMul (X ^ (ℓ % k) : F[X]))
          rwa [hp, sub_mul, one_mul, sub_sub_sub_cancel_left] at hd
        have hn : (X ^ (ℓ % k) - 1 : F[X]) ≠ 0 := by
          simpa only [C_1] using X_pow_sub_C_ne_zero hr (1 : F)
        have hd := natDegree_le_of_dvd hRest hn
        simp only [← C_1, natDegree_X_pow_sub_C] at hd
        exact (Nat.not_le_of_lt (Nat.mod_lt ℓ hk)) hd
      · rintro ⟨m, rfl⟩
        simpa only [pow_mul] using sub_one_dvd_pow_sub_one (X ^ k : F[X]) m

end Polynomial
