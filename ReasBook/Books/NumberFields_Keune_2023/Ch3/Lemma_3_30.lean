/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.Data.Nat.Factorization.Induction

/-! # Lemma 3.15 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open Polynomial

namespace Polynomial

theorem cyclotomic_dvd_cyclotomic_expand (R : Type u) [CommRing R] {m n : ℕ} (hm : 0 < m) :
    cyclotomic (m * n) R ∣ expand R m (cyclotomic n R) := by
  induction m using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a hp ih =>
    have ha : 0 < a := Nat.pos_of_mul_pos_left hm
    rw [expand_mul]
    apply dvd_trans _ (_root_.map_dvd (expand R p) (ih ha))
    rw [Nat.mul_assoc, Nat.mul_comm p (a * n)]
    by_cases hd : p ∣ a * n
    · rw [cyclotomic_expand_eq_cyclotomic hp hd]
    · rw [cyclotomic_expand_eq_cyclotomic_mul hp hd]
      exact dvd_mul_right _ _

theorem cyclotomic_dvd_cyclotomic_comp_X_pow (R : Type u) [CommRing R] {m n : ℕ} (hm : 0 < m) :
    cyclotomic (m * n) R ∣ (cyclotomic n R).comp (X ^ m) := by
  rw [← expand_eq_comp_X_pow]
  exact cyclotomic_dvd_cyclotomic_expand R hm

theorem cyclotomic_expand_eq_cyclotomic_of_dvd (R : Type u) [CommRing R] {n p : ℕ}
    (hp : Nat.Prime p) (hdiv : p ∣ n) :
    expand R p (cyclotomic n R) = cyclotomic (p * n) R := by
  simpa only [Nat.mul_comm n p] using cyclotomic_expand_eq_cyclotomic hp hdiv R

theorem cyclotomic_expand_eq_cyclotomic_mul_of_not_dvd (R : Type u) [CommRing R] {n p : ℕ}
    (hp : Nat.Prime p) (hdiv : ¬ p ∣ n) :
    expand R p (cyclotomic n R) = cyclotomic n R * cyclotomic (p * n) R := by
  simpa only [Nat.mul_comm n p, mul_comm (cyclotomic (p * n) R)] using
    cyclotomic_expand_eq_cyclotomic_mul hp hdiv R

end Polynomial
