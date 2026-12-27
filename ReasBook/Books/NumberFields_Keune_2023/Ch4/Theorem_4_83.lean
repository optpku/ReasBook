/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.RingTheory.MvPolynomial.Continuant
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import NumberFields_Keune_2023.Ch4.Remark_4_79_ContinuedFraction
public import Mathlib.Data.List.OfFn
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Theorem 4.40 · Keune, *Number Fields* -/

@[expose] public section

open MvPolynomial

namespace Continuant

universe u

theorem cfEval_eq_p_div_q {R : Type u} [CommRing R] [IsDomain R] (n : ℕ) (hn : 1 ≤ n) :
    ContinuedFraction.cfEval
        (List.ofFn fun j : Fin n ↦
          algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R)) (X (j : ℕ))) 0 =
      algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R)) (p (n + 1)) /
        algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R)) (q (n + 1)) := by
  cases n with
  | zero => omega
  | succ m =>
    let f := algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R))
    let L := fun k : ℕ => List.ofFn fun j : Fin k => f (X (j : ℕ))
    let e : MvPolynomial ℕ R →ₐ[R] R := MvPolynomial.aeval (fun i : ℕ => if i = m then (1 : R) else 0)
    have ex (i : ℕ) : e (X i) = if i = m then 1 else 0 := by
      simp only [e, MvPolynomial.aeval_X]
    have nz (a : MvPolynomial ℕ R) (ha : e a = 1) : f a ≠ 0 := by
      intro h
      have h' : a = 0 := (IsFractionRing.injective (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R))) (h.trans (map_zero f).symm)
      rw [h', map_zero] at ha
      exact zero_ne_one ha
    have hEnd (k : ℕ) (z : FractionRing (MvPolynomial ℕ R)) :
        ContinuedFraction.cfEval (L (k + 1)) z = ContinuedFraction.cfEval (L k) (f (X k) + z⁻¹) := by
      have hsnoc (l : List (FractionRing (MvPolynomial ℕ R))) (x : FractionRing (MvPolynomial ℕ R)) :
          ContinuedFraction.cfEval (l ++ [x]) z = ContinuedFraction.cfEval l (x + z⁻¹) := by
        induction l with
        | nil => rfl
        | cons d l ih =>
          change d + (ContinuedFraction.cfEval (l ++ [x]) z)⁻¹ = d + (ContinuedFraction.cfEval l (x + z⁻¹))⁻¹
          rw [ih]
      unfold L
      rw [List.ofFn_succ']
      simpa only [L, List.concat_eq_append, Fin.val_castSucc, Fin.val_last] using
        (hsnoc (L k) (f (X k)))
    have aux (k : ℕ) : ∀ a b : MvPolynomial ℕ R, k ≤ m → e a = 1 → e b = 1 →
        ContinuedFraction.cfEval (L k) (f a / f b) =
          f (a * p (k + 1) + b * p k) / f (a * q (k + 1) + b * q k) := by
      induction k with
      | zero =>
        intro a b hk ha hb
        change f a / f b = f (a * p 1 + b * p 0) / f (a * q 1 + b * q 0)
        simp only [p_one, p_zero, q_one, q_zero, mul_one, mul_zero, add_zero, zero_add]
      | succ k ih =>
        intro a b hk ha hb
        have hkm : k ≠ m := by omega
        have hnew : e (X k * a + b) = 1 := by
          rw [map_add, map_mul, ex, if_neg hkm, zero_mul, zero_add, hb]
        have hstep : f (X k) + (f a / f b)⁻¹ = f (X k * a + b) / f a := by
          rw [inv_div, map_add, map_mul, add_div, mul_div_cancel_right₀ _ (nz a ha)]
        have hp : (X k * a + b) * p (k + 1) + a * p k = a * p (k + 2) + b * p (k + 1) := by
          rw [p_add_two]
          ring
        have hq : (X k * a + b) * q (k + 1) + a * q k = a * q (k + 2) + b * q (k + 1) := by
          rw [q_add_two]
          ring
        have h := ih (X k * a + b) a (by omega) hnew ha
        rw [hp, hq] at h
        rw [hEnd, hstep]
        exact h
    change ContinuedFraction.cfEval (L (m + 1)) 0 = f (p (m + 2)) / f (q (m + 2))
    rw [hEnd, inv_zero, add_zero, p_add_two, q_add_two]
    have ht := aux m (X m) 1 le_rfl (by rw [ex, if_pos rfl]) (map_one e)
    simpa only [map_one, div_one, one_mul] using ht

theorem cfEval_mul_q_eq_p {R : Type u} [CommRing R] [IsDomain R] (n : ℕ) (hn : 1 ≤ n) :
    ContinuedFraction.cfEval
        (List.ofFn fun j : Fin n ↦
          algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R)) (X (j : ℕ))) 0 *
        algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R)) (q (n + 1)) =
      algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R)) (p (n + 1)) := by
  cases n with
  | zero => omega
  | succ m =>
    let f := algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R))
    let L := fun k : ℕ => List.ofFn fun j : Fin k => f (X (j : ℕ))
    let e : MvPolynomial ℕ R →ₐ[R] R := MvPolynomial.aeval (fun i : ℕ => if i = m then (1 : R) else 0)
    have ex (i : ℕ) : e (X i) = if i = m then 1 else 0 := by
      simp only [e, MvPolynomial.aeval_X]
    have nz (a : MvPolynomial ℕ R) (ha : e a = 1) : f a ≠ 0 := by
      intro h
      have h' : a = 0 := (IsFractionRing.injective (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R))) (h.trans (map_zero f).symm)
      rw [h', map_zero] at ha
      exact zero_ne_one ha
    have hEnd (k : ℕ) (z : FractionRing (MvPolynomial ℕ R)) :
        ContinuedFraction.cfEval (L (k + 1)) z = ContinuedFraction.cfEval (L k) (f (X k) + z⁻¹) := by
      have hsnoc (l : List (FractionRing (MvPolynomial ℕ R))) (x : FractionRing (MvPolynomial ℕ R)) :
          ContinuedFraction.cfEval (l ++ [x]) z = ContinuedFraction.cfEval l (x + z⁻¹) := by
        induction l with
        | nil => rfl
        | cons d l ih =>
          change d + (ContinuedFraction.cfEval (l ++ [x]) z)⁻¹ = d + (ContinuedFraction.cfEval l (x + z⁻¹))⁻¹
          rw [ih]
      unfold L
      rw [List.ofFn_succ']
      simpa only [L, List.concat_eq_append, Fin.val_castSucc, Fin.val_last] using
        (hsnoc (L k) (f (X k)))
    have aux (k : ℕ) : ∀ a b : MvPolynomial ℕ R, k ≤ m → e a = 1 → e b = 1 →
        ContinuedFraction.cfEval (L k) (f a / f b) * f (a * q (k + 1) + b * q k) =
          f (a * p (k + 1) + b * p k) := by
      induction k with
      | zero =>
        intro a b hk ha hb
        change f a / f b * f (a * q 1 + b * q 0) = f (a * p 1 + b * p 0)
        simp only [p_one, p_zero, q_one, q_zero, mul_one, mul_zero, add_zero, zero_add]
        exact div_mul_cancel₀ _ (nz b hb)
      | succ k ih =>
        intro a b hk ha hb
        have hkm : k ≠ m := by omega
        have hnew : e (X k * a + b) = 1 := by
          rw [map_add, map_mul, ex, if_neg hkm, zero_mul, zero_add, hb]
        have hstep : f (X k) + (f a / f b)⁻¹ = f (X k * a + b) / f a := by
          rw [inv_div, map_add, map_mul, add_div, mul_div_cancel_right₀ _ (nz a ha)]
        have hp : (X k * a + b) * p (k + 1) + a * p k = a * p (k + 2) + b * p (k + 1) := by
          rw [p_add_two]
          ring
        have hq : (X k * a + b) * q (k + 1) + a * q k = a * q (k + 2) + b * q (k + 1) := by
          rw [q_add_two]
          ring
        have h := ih (X k * a + b) a (by omega) hnew ha
        rw [hp, hq] at h
        rw [hEnd, hstep]
        exact h
    change ContinuedFraction.cfEval (L (m + 1)) 0 * f (q (m + 2)) = f (p (m + 2))
    rw [hEnd, inv_zero, add_zero, q_add_two, p_add_two]
    have ht := aux m (X m) 1 le_rfl (by rw [ex, if_pos rfl]) (map_one e)
    simpa only [map_one, div_one, one_mul] using ht

end Continuant
