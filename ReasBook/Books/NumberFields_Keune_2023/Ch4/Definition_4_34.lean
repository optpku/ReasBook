/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import NumberFields_Keune_2023.Ch4.Notation_4_35
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.Minpoly.Basic

@[expose] public section

noncomputable section

open Polynomial

namespace Complex

def HasPrimitiveQuadraticPoly (γ : ℂ) (a b c : ℤ) : Prop :=
  0 < a ∧ (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) ∧
    (a : ℂ) * γ ^ 2 + (b : ℂ) * γ + (c : ℂ) = 0

theorem quadraticNumberDisc_eq_discrim {x : ℂ} (h : IsQuadraticNumber x)
    {a b c : ℤ} (hp : HasPrimitiveQuadraticPoly x a b c) :
    quadraticNumberDisc x = discrim a b c := by
  unfold IsQuadraticNumber at h
  obtain ⟨ha, hprim, hroot⟩ := hp
  have hi : IsIntegral ℚ x := by
    by_contra hn
    rw [minpoly.eq_zero hn, natDegree_zero] at h
    omega
  have hm2 : (minpoly ℚ x).coeff 2 = 1 := by
    simpa only [h] using (minpoly.monic hi).coeff_natDegree
  let P : ℚ[X] :=
    C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)
  have hev : aeval x P = 0 := by
    simpa [P] using hroot
  -- The leading terms cancel. The difference is divisible by the
  -- minimal polynomial but has degree at most one.
  have hP : P = C (a : ℚ) * minpoly ℚ x := by
    apply sub_eq_zero.mp
    by_contra hn
    have hdvd : minpoly ℚ x ∣ P - C (a : ℚ) * minpoly ℚ x := by
      apply minpoly.dvd ℚ x
      rw [map_sub, map_mul, hev, minpoly.aeval, mul_zero, sub_zero]
    have hl := natDegree_le_of_dvd hdvd hn
    rw [h] at hl
    have hu : (P - C (a : ℚ) * minpoly ℚ x).natDegree ≤ 1 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn'
      simp only [P, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow,
        coeff_X, coeff_C]
      by_cases hn2 : n = 2
      · subst n
        norm_num [hm2]
      · have hn0 : n ≠ 0 := by omega
        have hn1 : n ≠ 1 := by omega
        have hm : (minpoly ℚ x).coeff n = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hm, hn0, hn2, Ne.symm hn1]
    omega
  -- Read off the two nonleading coefficients.
  have hb : (b : ℚ) = (a : ℚ) * (minpoly ℚ x).coeff 1 := by
    have he := congrArg (fun p : ℚ[X] => p.coeff 1) hP
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at he
    norm_num at he
    exact he
  have hc : (c : ℚ) = (a : ℚ) * (minpoly ℚ x).coeff 0 := by
    have he := congrArg (fun p : ℚ[X] => p.coeff 0) hP
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at he
    norm_num at he
    exact he
  -- A reduced denominator divides every integer clearing that denominator.
  have hnum (r : ℚ) : (r.num : ℚ) = r * (r.den : ℚ) := by
    have hd : (r.den : ℚ) ≠ 0 := by
      exact_mod_cast r.den_ne_zero
    exact (div_eq_iff hd).mp (Rat.num_div_den r)
  have hden (r : ℚ) (z : ℤ) (hz : (z : ℚ) = (a : ℚ) * r) :
      r.den ∣ a.natAbs := by
    have he : (r.num : ℚ) * (a : ℚ) = (r.den : ℚ) * (z : ℚ) := by
      rw [hz, hnum r]
      ring
    have he' : r.num * a = (r.den : ℤ) * z := by
      exact_mod_cast he
    have hd : r.den ∣ r.num.natAbs * a.natAbs := by
      refine ⟨z.natAbs, ?_⟩
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
        congrArg Int.natAbs he'
    apply r.reduced.symm.dvd_of_dvd_mul_left
    simpa only [Nat.mul_comm] using hd
  have hsa : quadraticDiscScale x ∣ a := by
    have hlcm := Nat.lcm_dvd (hden _ b hb) (hden _ c hc)
    have ht : quadraticDiscScale x ∣ (a.natAbs : ℤ) := by
      unfold quadraticDiscScale
      exact_mod_cast hlcm
    simpa only [Int.natCast_natAbs, abs_of_pos ha] using ht
  have hspos : 0 < quadraticDiscScale x := by
    unfold quadraticDiscScale
    exact_mod_cast Nat.lcm_pos
      (Nat.pos_of_ne_zero ((minpoly ℚ x).coeff 1).den_ne_zero)
      (Nat.pos_of_ne_zero ((minpoly ℚ x).coeff 0).den_ne_zero)
  -- Multiplication by the lcm makes each relevant coefficient integral.
  have hscaled (n : ℕ)
      (hd : (((minpoly ℚ x).coeff n).den : ℤ) ∣ quadraticDiscScale x) :
      (quadraticDiscCoeff x n : ℚ) =
        (quadraticDiscScale x : ℚ) * (minpoly ℚ x).coeff n := by
    obtain ⟨t, ht⟩ := hd
    have he : (quadraticDiscScale x : ℚ) * (minpoly ℚ x).coeff n =
        ((t * ((minpoly ℚ x).coeff n).num : ℤ) : ℚ) := by
      rw [ht]
      push_cast
      rw [hnum ((minpoly ℚ x).coeff n)]
      ring
    unfold quadraticDiscCoeff
    rw [he]
    simp only [Rat.num_intCast]
  have hs1 : (quadraticDiscCoeff x 1 : ℚ) =
      (quadraticDiscScale x : ℚ) * (minpoly ℚ x).coeff 1 := by
    apply hscaled
    unfold quadraticDiscScale
    exact_mod_cast Nat.dvd_lcm_left
      ((minpoly ℚ x).coeff 1).den ((minpoly ℚ x).coeff 0).den
  have hs0 : (quadraticDiscCoeff x 0 : ℚ) =
      (quadraticDiscScale x : ℚ) * (minpoly ℚ x).coeff 0 := by
    apply hscaled
    unfold quadraticDiscScale
    exact_mod_cast Nat.dvd_lcm_right
      ((minpoly ℚ x).coeff 1).den ((minpoly ℚ x).coeff 0).den
  -- The quotient a / scale divides all three primitive coefficients.
  obtain ⟨d, hd⟩ := hsa
  have hb' : b = d * quadraticDiscCoeff x 1 := by
    have he : (b : ℚ) = (d : ℚ) * (quadraticDiscCoeff x 1 : ℚ) := by
      rw [hs1, hb, hd]
      push_cast
      ring
    exact_mod_cast he
  have hc' : c = d * quadraticDiscCoeff x 0 := by
    have he : (c : ℚ) = (d : ℚ) * (quadraticDiscCoeff x 0 : ℚ) := by
      rw [hs0, hc, hd]
      push_cast
      ring
    exact_mod_cast he
  have hu : IsUnit d :=
    hprim d ⟨quadraticDiscScale x, hd.trans (mul_comm _ _)⟩
      ⟨quadraticDiscCoeff x 1, hb'⟩ ⟨quadraticDiscCoeff x 0, hc'⟩
  have hd1 : d = 1 := by
    rcases Int.isUnit_iff.mp hu with hu' | hu'
    · exact hu'
    · rw [hu', mul_neg_one] at hd
      omega
  rw [hd1, mul_one] at hd
  rw [hd1, one_mul] at hb' hc'
  unfold quadraticNumberDisc
  rw [hd, hb', hc']

theorem scaled_quad {x : ℂ} (h : IsQuadraticNumber x)
    {a b c : ℤ} (hp : HasPrimitiveQuadraticPoly x a b c) :
    IsQuadraticNumber ((a : ℂ) * x) ∧
      HasPrimitiveQuadraticPoly ((a : ℂ) * x) 1 b (a * c) := by
  unfold IsQuadraticNumber at h
  obtain ⟨ha, _, hroot⟩ := hp
  have ha0 : (a : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt ha
  have hroot' : ((a : ℂ) * x) ^ 2 + (b : ℂ) * ((a : ℂ) * x) +
      ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    calc
      _ = (a : ℂ) * ((a : ℂ) * x ^ 2 + (b : ℂ) * x + (c : ℂ)) := by ring
      _ = 0 := by rw [hroot, mul_zero]
  constructor
  · let y : ℂ := (a : ℂ) * x
    let P : ℚ[X] := X ^ 2 + C (b : ℚ) * X + C ((a * c : ℤ) : ℚ)
    change (minpoly ℚ y).natDegree = 2
    have hev : aeval y P = 0 := by
      simpa [P, y] using hroot'
    have hdvd : minpoly ℚ y ∣ P := minpoly.dvd ℚ y hev
    have hP2 : P.coeff 2 = 1 := by
      simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hP0 : P ≠ 0 := by
      intro hz
      rw [hz, coeff_zero] at hP2
      exact zero_ne_one hP2
    have hPdeg : P.natDegree ≤ 2 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      have hn2 : n ≠ 2 := by omega
      simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      simp [hn0, hn2, Ne.symm hn1]
    have hle : (minpoly ℚ y).natDegree ≤ 2 :=
      (natDegree_le_of_dvd hdvd hP0).trans hPdeg
    have hi : IsIntegral ℚ y := by
      by_contra hn
      rw [minpoly.eq_zero hn, zero_dvd_iff] at hdvd
      exact hP0 hdvd
    have hpos : 0 < (minpoly ℚ y).natDegree := minpoly.natDegree_pos hi
    -- If a*x were rational, division by the nonzero integer a
    -- would make x rational as well.
    have hne1 : (minpoly ℚ y).natDegree ≠ 1 := by
      intro h1
      rw [minpoly.natDegree_eq_one_iff] at h1
      obtain ⟨r, hr⟩ := h1
      have hr' : algebraMap ℚ ℂ r = (a : ℂ) * x := by
        exact hr
      have hx' : algebraMap ℚ ℂ (r / (a : ℚ)) = x := by
        rw [map_div₀, map_intCast, hr']
        apply (div_eq_iff ha0).mpr
        exact mul_comm _ _
      have hx1 : (minpoly ℚ x).natDegree = 1 := by
        rw [minpoly.natDegree_eq_one_iff]
        exact ⟨r / (a : ℚ), hx'⟩
      omega
    omega
  · refine ⟨by decide, ?_, ?_⟩
    · intro d hd _ _
      exact isUnit_of_dvd_one hd
    · simpa using hroot'

end Complex

namespace RealQuadratic

def HasPrimitivePoly (γ : ℝ) (a b c : ℤ) : Prop :=
  0 < a ∧ (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) ∧
    (a : ℝ) * γ ^ 2 + (b : ℝ) * γ + (c : ℝ) = 0

end RealQuadratic
