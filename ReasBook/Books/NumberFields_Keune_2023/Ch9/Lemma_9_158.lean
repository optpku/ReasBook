/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Lemma_9_158_Kronecker
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Lemma 9.78 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberTheorySymbols
open ZMod

private theorem odd_natAbs_of_mod {n : ℤ} (h : n % 2 = 1) : Odd n.natAbs := by
  have h' : ((n.natAbs : ℤ) % 2) = 1 := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 n with hn | hn
    · simpa only [abs_of_nonneg hn] using h
    · rw [abs_of_neg hn]
      omega
  exact Nat.odd_iff.mpr (by exact_mod_cast h')

private theorem even_natAbs_of_mod {n : ℤ} (h : n % 2 = 0) : 2 ∣ n.natAbs := by
  apply Int.natCast_dvd_natCast.mp
  exact Int.dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero h)

private theorem kronecker_four_mul_even {m n : ℤ} (hm : m < 0) (hn : n % 2 = 0) :
    kroneckerValue (4 * m) n = 0 := by
  by_cases hz : n = 0
  · subst n
    have hd : (4 * m).natAbs ≠ 1 := by
      rw [Int.natAbs_mul]
      change 4 * m.natAbs ≠ 1
      omega
    simp [kroneckerValue, hd]
  · have hpd := Nat.prime_two.factorization_pos_of_dvd
      (Int.natAbs_ne_zero.mpr hz) (even_natAbs_of_mod hn)
    simp [kroneckerValue, hz, kroneckerFactorTwo, show (4 * m) % 2 = 0 by omega,
      zero_pow hpd.ne']

private theorem kronecker_four_mul_odd {m n : ℤ} (hn : n % 2 = 1) :
    kroneckerValue (4 * m) n = J(m | n.natAbs) * kroneckerSign (4 * m) n := by
  have hno := odd_natAbs_of_mod hn
  have hz : n ≠ 0 := by omega
  have hf : n.natAbs.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hno.not_two_dvd_nat
  simp [kroneckerValue, kroneckerFactorTwo, hz, hf, jacobiSym.mul_left,
    jacobiSym.at_four hno]

private theorem chi4_natAbs_sign (D n : ℤ) (hD : D < 0) (hn : n % 2 = 1) :
    χ₄ n.natAbs * kroneckerSign D n = χ₄ n := by
  rw [← Int.cast_natCast (R := ZMod 4) n.natAbs, χ₄_int_eq_if_mod_four, χ₄_int_eq_if_mod_four,
    Int.natCast_natAbs]
  by_cases h : n < 0
  · rw [abs_of_neg h]
    simp only [kroneckerSign, hD, h, and_self, if_true]
    split_ifs <;> norm_num at * <;> omega
  · simp [abs_of_nonneg (le_of_not_gt h), kroneckerSign, h]

private theorem chi8_natAbs_eq (n : ℤ) :
    χ₈ n.natAbs = χ₈ n := by
  rw [← Int.cast_natCast (R := ZMod 8) n.natAbs, χ₈_int_eq_if_mod_eight,
    χ₈_int_eq_if_mod_eight, Int.natCast_natAbs]
  by_cases h : n < 0
  · rw [abs_of_neg h]
    split_ifs <;> omega
  · rw [abs_of_nonneg (le_of_not_gt h)]

private theorem signed_jacobi_neg_nat {D n : ℤ} (hD : D < 0) (hn : n % 2 = 1)
    (q : ℕ) (hq : Odd q) :
    J(-(q : ℤ) | n.natAbs) * kroneckerSign D n =
      (if q % 4 = 1 then χ₄ n else 1) * J(n | q) := by
  have hb := odd_natAbs_of_mod hn
  have hswap := jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hq) (Nat.odd_iff.mp hb)
  rw [jacobiSym.neg _ hb]
  have hAbs : ((n.natAbs : ℕ) : ℤ) = |n| := Int.natCast_natAbs n
  have hswap₁ := jacobiSym.quadratic_reciprocity_one_mod_four (a := q) (b := n.natAbs)
  have hflip := chi4_natAbs_sign D n hD hn
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq) with hq1 | hq3
  · have hj : J((n.natAbs : ℤ) | q) = J(n | q) := by
      rw [hAbs]
      by_cases h : n < 0
      · rw [abs_of_neg h, jacobiSym.neg _ hq, χ₄_nat_one_mod_four hq1, one_mul]
      · rw [abs_of_nonneg (le_of_not_gt h)]
    rw [hswap₁ hq1 hb, hj, if_pos hq1, ← hflip]
    ring
  · have hj : J((n.natAbs : ℤ) | q) * kroneckerSign D n = J(n | q) := by
      rw [hAbs]
      by_cases h : n < 0
      · rw [abs_of_neg h, jacobiSym.neg _ hq, χ₄_nat_three_mod_four hq3]
        simp [kroneckerSign, hD, h]
      · simp [abs_of_nonneg (le_of_not_gt h), kroneckerSign, h]
    have hc : χ₄ n.natAbs * J((q : ℤ) | n.natAbs) = J((n.natAbs : ℤ) | q) := by
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hb) with h1 | h3
      · rw [χ₄_nat_one_mod_four h1, one_mul]
        simpa [hq3, h1] using hswap.symm
      · rw [χ₄_nat_three_mod_four h3, ← hswap]
        simp [hq3, h3]
    rw [hc, hj, if_neg (by omega : q % 4 ≠ 1), one_mul]

private theorem jacobi_add_mul_modulus (q : ℕ) (n k : ℤ) :
    J(n + k * (q : ℤ) | q) = J(n | q) := by
  apply jacobiSym.mod_left'
  rw [Int.add_mul_emod_self_right]

theorem kroneckerValue_quadraticDiscriminant_sub_two_mul_eq_neg (m : ℤ) (hm : Squarefree m)
    (hmod : m % 4 = 2 ∨ m % 4 = 3) (hmneg : m < 0) (n : ℤ) :
    kroneckerValue (quadraticDiscriminant m) (n - 2 * m)
      = -kroneckerValue (quadraticDiscriminant m) n := by
  have hd : quadraticDiscriminant m = 4 * m := by
    unfold quadraticDiscriminant
    exact if_neg (by omega)
  rw [hd]
  by_cases hn : n % 2 = 0
  · rw [kronecker_four_mul_even hmneg hn, kronecker_four_mul_even hmneg (by omega)]
    simp
  have hn' : n % 2 = 1 := by omega
  have hn₂ : (n - 2 * m) % 2 = 1 := by omega
  rw [kronecker_four_mul_odd hn', kronecker_four_mul_odd hn₂]
  have hDm : 4 * m < 0 := by omega
  rcases hmod with h | h
  · let q := (-m / 2).toNat
    have hmq : m = 2 * -(q : ℤ) := by
      dsimp [q]
      omega
    have hq : Odd q := Nat.odd_iff.mpr (by dsimp [q]; omega)
    have hr (y : ℤ) (hy : y % 2 = 1) :
        J(m | y.natAbs) * kroneckerSign (4 * m) y =
          χ₈ y * ((if q % 4 = 1 then χ₄ y else 1) * J(y | q)) := by
      nth_rw 1 [hmq]
      rw [jacobiSym.mul_left, jacobiSym.at_two (odd_natAbs_of_mod hy), mul_assoc,
        signed_jacobi_neg_nat hDm hy q hq, chi8_natAbs_eq]
    rw [hr _ hn', hr _ hn₂]
    have hshift : n - 2 * m = n + 4 * (q : ℤ) := by omega
    have hχ4 : χ₄ (n - 2 * m : ℤ) = χ₄ n := by
      simp only [χ₄_int_eq_if_mod_four, show (n - 2 * m) % 4 = n % 4 by omega, hn', hn₂]
    have hχ8 : χ₈ (n - 2 * m : ℤ) = -χ₈ n := by
      rw [χ₈_int_eq_if_mod_eight, χ₈_int_eq_if_mod_eight]
      have hq' := Nat.odd_iff.mp hq
      split_ifs <;> norm_num at * <;> omega
    rw [hχ4, hχ8, hshift, jacobi_add_mul_modulus]
    ring
  · let q := (-m).toNat
    have hmq : m = -(q : ℤ) := by dsimp [q]; omega
    have hq1 : q % 4 = 1 := by dsimp [q]; omega
    have hq : Odd q := Nat.odd_iff.mpr (by omega)
    have hr (y : ℤ) (hy : y % 2 = 1) :
        J(m | y.natAbs) * kroneckerSign (4 * m) y = χ₄ y * J(y | q) := by
      nth_rw 1 [hmq]
      rw [signed_jacobi_neg_nat hDm hy q hq, if_pos hq1]
    rw [hr _ hn', hr _ hn₂]
    have hshift : n - 2 * m = n + 2 * (q : ℤ) := by omega
    have hχ4 : χ₄ (n - 2 * m : ℤ) = -χ₄ n := by
      rw [χ₄_int_eq_if_mod_four, χ₄_int_eq_if_mod_four]
      split_ifs <;> norm_num at * <;> omega
    rw [hχ4, hshift, jacobi_add_mul_modulus]
    ring
