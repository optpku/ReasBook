/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Notation_4_35
public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import NumberFields_Keune_2023.Ch4.Notation_4_41
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

/-! # Proposition 4.24 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Polynomial

namespace QuadraticDiscriminant

variable {F : Type*} [Field F] [CharZero F]

private def scale (x : F) : ℤ :=
  (((minpoly ℚ x).coeff 1).den.lcm ((minpoly ℚ x).coeff 0).den : ℤ)

private def coeff (x : F) (n : ℕ) : ℤ := ((scale x : ℚ) * (minpoly ℚ x).coeff n).num

private def value (x : F) : ℤ := discrim (scale x) (coeff x 1) (coeff x 0)

private def equation (a b c : ℚ) : ℚ[X] := C a * X ^ 2 + C b * X + C c

private theorem coeff_equation_two (a b c : ℚ) : (equation a b c).coeff 2 = a := by
  simp [equation, coeff_C_mul, coeff_X_pow]

private theorem coeff_equation_one (a b c : ℚ) : (equation a b c).coeff 1 = b := by
  simp [equation, coeff_C_mul, coeff_X_pow, coeff_C]

private theorem coeff_equation_zero (a b c : ℚ) : (equation a b c).coeff 0 = c := by
  simp [equation, coeff_X_pow, coeff_X, coeff_C]

private theorem degree_equation (a b c : ℚ) : (equation a b c).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h2 : n ≠ 2 := (ne_of_gt hn)
  have h1 : n ≠ 1 := by omega
  have h0 : n ≠ 0 := by omega
  simp [equation, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, h2, h0, Ne.symm h1]

private theorem aeval_equation (x : F) (a b c : ℚ) :
    aeval x (equation a b c) = (a : F) * x ^ 2 + (b : F) * x + (c : F) := by
  simp [equation]

private theorem integralOfDegreeTwo {x : F} (hx : (minpoly ℚ x).natDegree = 2) :
    IsIntegral ℚ x :=
  minpoly.ne_zero_iff.mp (by intro h; simp [h] at hx)

private theorem minpoly_as_equation {x : F} (hx : (minpoly ℚ x).natDegree = 2) :
    minpoly ℚ x = equation 1 ((minpoly ℚ x).coeff 1) ((minpoly ℚ x).coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · rw [coeff_equation_zero]
  · rw [coeff_equation_one]
  · rw [coeff_equation_two]
    change (minpoly ℚ x).coeff 2 = 1
    rw [← hx, coeff_natDegree, (minpoly.monic (integralOfDegreeTwo hx)).leadingCoeff]
  · have h : 2 < n + 1 + 1 + 1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt (by simpa only [hx] using h),
      coeff_eq_zero_of_natDegree_lt ((degree_equation _ _ _).trans_lt h)]

private theorem coeff_cast (x : F) {n : ℕ} (hn : n = 1 ∨ n = 0) :
    (coeff x n : ℚ) = (scale x : ℚ) * (minpoly ℚ x).coeff n := by
  let q := (minpoly ℚ x).coeff n
  have hd : (q.den : ℤ) ∣ scale x := by
    rcases hn with rfl | rfl
    · exact Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)
    · exact Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right _ _)
  obtain ⟨m, hm⟩ := hd
  change (((scale x : ℚ) * q).num : ℚ) = _
  apply Rat.coe_int_num_of_den_eq_one
  have hval : (scale x : ℚ) * q = ((m * q.num : ℤ) : ℚ) := by
    have hdn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
      rw [mul_comm, ← eq_div_iff hdn]
      exact (Rat.num_div_den q).symm
    rw [hm, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    calc
      _ = (m : ℚ) * ((q.den : ℚ) * q) := by ring
      _ = _ := by rw [hq]
  rw [hval, Rat.den_intCast]

private theorem is_root {x : F} (hx : (minpoly ℚ x).natDegree = 2) :
    (scale x : F) * x ^ 2 + (coeff x 1 : F) * x + (coeff x 0 : F) = 0 := by
  have h := minpoly.aeval ℚ x
  rw [minpoly_as_equation hx, aeval_equation] at h
  have hcast (n : ℕ) (hn : n = 1 ∨ n = 0) :
      (coeff x n : F) = (scale x : F) * (((minpoly ℚ x).coeff n : ℚ) : F) := by
    exact_mod_cast coeff_cast x hn
  rw [hcast 1 (.inl rfl), hcast 0 (.inr rfl)]
  push_cast at h
  linear_combination (scale x : F) * h

private theorem scale_dvd {x : F} {a b c : ℤ}
    (hb : (b : ℚ) = (a : ℚ) * (minpoly ℚ x).coeff 1)
    (hc : (c : ℚ) = (a : ℚ) * (minpoly ℚ x).coeff 0) :
    scale x ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have den_dvd {y : ℚ} {z : ℤ} (h : (z : ℚ) = (a : ℚ) * y) : (y.den : ℤ) ∣ a := by
    have he : y = Rat.divInt z a := by
      rw [Rat.divInt_eq_div]
      apply (eq_div_iff haq).mpr
      simpa only [mul_comm] using h.symm
    rw [he]
    exact Rat.den_dvd z a
  change ((Nat.lcm ((minpoly ℚ x).coeff 1).den ((minpoly ℚ x).coeff 0).den : ℕ) : ℤ) ∣ a
  rw [Int.natCast_dvd]
  exact Nat.lcm_dvd (Int.natCast_dvd.mp (den_dvd hb)) (Int.natCast_dvd.mp (den_dvd hc))

private theorem value_dvd_equation {x : F} (hx : (minpoly ℚ x).natDegree = 2) {a b c : ℤ}
    (hroot : (a : F) * x ^ 2 + (b : F) * x + (c : F) = 0) :
    ∃ k : ℤ, discrim a b c = k ^ 2 * value x := by
  let p := equation (a : ℚ) (b : ℚ) (c : ℚ)
  have hr : aeval x p = 0 := by
    rw [aeval_equation]
    exact_mod_cast hroot
  have hp := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (integralOfDegreeTwo hx)) (minpoly.dvd ℚ x hr)
    (show p.natDegree ≤ (minpoly ℚ x).natDegree by rw [hx]; exact degree_equation _ _ _)
  have hlead : p.leadingCoeff = (a : ℚ) := by
    have he := congrArg (fun q : ℚ[X] => q.coeff 2) hp
    have h2 : (minpoly ℚ x).coeff 2 = 1 := by
      rw [← hx, coeff_natDegree, (minpoly.monic (integralOfDegreeTwo hx)).leadingCoeff]
    simpa only [p, coeff_equation_two, coeff_C_mul, h2, mul_one] using he.symm
  have hb : (b : ℚ) = (a : ℚ) * (minpoly ℚ x).coeff 1 := by
    simpa only [p, coeff_equation_one, coeff_C_mul, hlead] using
      congrArg (fun q : ℚ[X] => q.coeff 1) hp
  have hc : (c : ℚ) = (a : ℚ) * (minpoly ℚ x).coeff 0 := by
    simpa only [p, coeff_equation_zero, coeff_C_mul, hlead] using
      congrArg (fun q : ℚ[X] => q.coeff 0) hp
  obtain ⟨k, hk⟩ := scale_dvd hb hc
  refine ⟨k, ?_⟩
  have hb' : b = k * coeff x 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [hb, hk, Int.cast_mul, Int.cast_mul, coeff_cast x (.inl rfl)]
    ring
  have hc' : c = k * coeff x 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [hc, hk, Int.cast_mul, Int.cast_mul, coeff_cast x (.inr rfl)]
    ring
  rw [hk, hb', hc']
  unfold value discrim
  ring

private theorem of_equation_irrat {x : F} (hx : x ∉ Set.range (algebraMap ℚ F)) {a b c : ℤ}
    (ha : a ≠ 0) (hroot : (a : F) * x ^ 2 + (b : F) * x + (c : F) = 0) :
    (minpoly ℚ x).natDegree = 2 := by
  let p := equation (a : ℚ) (b : ℚ) (c : ℚ)
  have hr : aeval x p = 0 := by
    rw [aeval_equation]
    exact_mod_cast hroot
  have hp : p ≠ 0 := by
    intro h
    have hh := congrArg (fun q : ℚ[X] => q.coeff 2) h
    simp [p, coeff_equation_two, ha] at hh
  have hi : IsIntegral ℚ x := IsAlgebraic.isIntegral ⟨p, hp, hr⟩
  apply le_antisymm
  · exact (natDegree_le_of_dvd (minpoly.dvd ℚ x hr) hp).trans (degree_equation _ _ _)
  · exact (minpoly.two_le_natDegree_iff hi).mpr hx

private theorem notRat {x : F} (hx : (minpoly ℚ x).natDegree = 2) :
    x ∉ Set.range (algebraMap ℚ F) := by
  rintro ⟨q, rfl⟩
  rw [minpoly.eq_X_sub_C, natDegree_X_sub_C] at hx
  omega

private theorem linearRoot {x : F} (hx : x ∉ Set.range (algebraMap ℚ F)) {a b : ℤ}
    (h : (a : F) * x + (b : F) = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · exact ⟨ha, by exact_mod_cast (show (b : F) = 0 by simpa [ha] using h)⟩
  · exfalso
    apply hx
    refine ⟨-(b : ℚ) / (a : ℚ), ?_⟩
    rw [map_div₀, map_neg, map_intCast, map_intCast,
      div_eq_iff (by exact_mod_cast ha : (a : F) ≠ 0)]
    linear_combination -h

private theorem scale_ne_zero (x : F) : scale x ≠ 0 := by
  unfold scale
  exact_mod_cast Nat.lcm_ne_zero (Rat.den_ne_zero _) (Rat.den_ne_zero _)

private theorem value_ne_zero {x : F} (hx : (minpoly ℚ x).natDegree = 2) : value x ≠ 0 := by
  intro hd
  let a := scale x
  let b := coeff x 1
  let c := coeff x 0
  have hr := is_root hx
  have hd' : (b : F) ^ 2 - 4 * (a : F) * (c : F) = 0 := by
    have hi : b ^ 2 - 4 * a * c = 0 := hd
    exact_mod_cast hi
  have hs : (2 * (a : F) * x + (b : F)) ^ 2 = 0 := by
    linear_combination (4 * (a : F)) * hr + hd'
  have hl : ((2 * a : ℤ) : F) * x + (b : F) = 0 := by
    push_cast
    exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hs
  exact (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) (scale_ne_zero x))
    (linearRoot (notRat hx) hl).1

private theorem step {x y : F} (hx : (minpoly ℚ x).natDegree = 2)
    (hy : y ∉ Set.range (algebraMap ℚ F)) (u v w t : ℤ)
    (hdet : (u * t - v * w) ^ 2 = 1)
    (hxy : ((w : F) * x + (t : F)) * y = (u : F) * x + (v : F)) :
    (minpoly ℚ y).natDegree = 2 ∧ ∃ k : ℤ, value x = k ^ 2 * value y := by
  let a := scale x
  let b := coeff x 1
  let c := coeff x 0
  let A := a * t ^ 2 - b * t * w + c * w ^ 2
  let B := -2 * a * t * v + b * (t * u + v * w) - 2 * c * u * w
  let C := a * v ^ 2 - b * v * u + c * u ^ 2
  have hlin : (t : F) * y - (v : F) = ((u : F) - (w : F) * y) * x := by
    linear_combination hxy
  have hr : (A : F) * y ^ 2 + (B : F) * y + (C : F) = 0 := by
    calc
      _ = (a : F) * ((t : F) * y - (v : F)) ^ 2 +
          (b : F) * ((t : F) * y - (v : F)) * ((u : F) - (w : F) * y) +
          (c : F) * ((u : F) - (w : F) * y) ^ 2 := by
        dsimp [A, B, C]
        push_cast
        ring
      _ = 0 := by
        rw [hlin]
        linear_combination (((u : F) - (w : F) * y) ^ 2) * (is_root hx)
  have hd : discrim A B C = value x := by
    calc
      _ = (u * t - v * w) ^ 2 * value x := by
        unfold value discrim
        dsimp [A, B, C, a, b, c]
        ring
      _ = _ := by rw [hdet, one_mul]
  have hA : A ≠ 0 := by
    intro hA
    have h := linearRoot hy (show (B : F) * y + (C : F) = 0 by simpa [hA] using hr)
    simp [discrim, hA, h.1, h.2] at hd
    exact value_ne_zero hx hd.symm
  have hdy := of_equation_irrat hy hA hr
  obtain ⟨k, hk⟩ := value_dvd_equation hdy hr
  exact ⟨hdy, k, hd.symm.trans hk⟩

private theorem invariant {x y : F} (hx : (minpoly ℚ x).natDegree = 2)
    (u v w t : ℤ) (hdet : IsUnit (u * t - v * w))
    (hxy : ((w : F) * x + (t : F)) * y = (u : F) * x + (v : F)) :
    (minpoly ℚ y).natDegree = 2 ∧ value x = value y := by
  have hy : y ∉ Set.range (algebraMap ℚ F) := by
    rintro ⟨q, rfl⟩
    have hh : ((u : ℚ) - (w : ℚ) * q) = 0 ∧ (v : ℚ) - (t : ℚ) * q = 0 := by
      by_cases h : (u : ℚ) - (w : ℚ) * q = 0
      · refine ⟨h, ?_⟩
        apply (algebraMap ℚ F).injective
        have h' := congrArg (algebraMap ℚ F) h
        simp only [map_sub, map_mul, map_intCast, map_zero] at h' ⊢
        linear_combination -hxy - x * h'
      · exfalso
        apply notRat hx
        refine ⟨-((v : ℚ) - (t : ℚ) * q) / ((u : ℚ) - (w : ℚ) * q), ?_⟩
        simp only [map_div₀, map_neg, map_sub, map_mul, map_intCast]
        have hn : (u : F) - (w : F) * (algebraMap ℚ F) q ≠ 0 := by
          simpa only [map_sub, map_mul, map_intCast, map_zero] using
            (algebraMap ℚ F).injective.ne h
        apply (div_eq_iff hn).mpr
        linear_combination hxy
    have hz : (u * t - v * w : ℤ) = 0 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      linear_combination (t : ℚ) * hh.1 - (w : ℚ) * hh.2
    exact hdet.ne_zero hz
  have hdet₂ : (u * t - v * w) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hdet with h | h <;> simp [h]
  obtain ⟨hydeg, k, hk⟩ := step hx hy u v w t hdet₂ hxy
  have hdu : (t * u - -v * -w) ^ 2 = 1 := by
    convert hdet₂ using 1; ring
  have hxy' : ((↑(-w) : F) * y + (u : F)) * x = (t : F) * y + (↑(-v) : F) := by
    push_cast
    linear_combination -hxy
  obtain ⟨_, l, hl⟩ := step hydeg (notRat hx) t (-v) (-w) u hdu hxy'
  have hs : (k * l) ^ 2 = 1 := by
    apply mul_right_cancel₀ (value_ne_zero hx)
    calc
      _ = k ^ 2 * (l ^ 2 * value x) := by ring
      _ = _ := by rw [← hl, ← hk, one_mul]
  have hku : IsUnit k := by
    apply isUnit_of_dvd_one
    refine ⟨k * l ^ 2, ?_⟩
    linear_combination -hs
  have hk' : k ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hku with h | h <;> simp [h]
  exact ⟨hydeg, by simpa only [hk', one_mul] using hk⟩

end QuadraticDiscriminant

namespace Complex

theorem quadraticNumberDisc_eq_of_isEquivalent {γ₁ γ₂ : ℂ}
    (h₁ : IsQuadraticNumber γ₁) (h₂ : IsQuadraticNumber γ₂)
    (h : IsEquivalent γ₁ γ₂) : quadraticNumberDisc γ₁ = quadraticNumberDisc γ₂ :=
  by
  obtain ⟨A, hA⟩ := h
  have hdet : IsUnit (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
    simpa only [Matrix.det_fin_two] using Matrix.isUnits_det_units A
  have hden : (A 1 0 : ℂ) * γ₁ + (A 1 1 : ℂ) ≠ 0 := by
    intro hh
    obtain ⟨hl, hr⟩ := QuadraticDiscriminant.linearRoot
      (QuadraticDiscriminant.notRat h₁) hh
    apply hdet.ne_zero
    simp [hl, hr]
  have hh : ((A 1 0 : ℂ) * γ₁ + (A 1 1 : ℂ)) * γ₂ =
      (A 0 0 : ℂ) * γ₁ + (A 0 1 : ℂ) := by
    rw [← hA, moebius, mul_div_cancel₀ _ hden]
  exact (QuadraticDiscriminant.invariant h₁ _ _ _ _ hdet hh).2

end Complex

namespace RealQuadratic

/-- Unimodular transformations preserve quadratic degree and discriminant. The matrix action
is expressed after clearing the denominator. -/
theorem quadratic_disc_of_unimodular {x y : ℝ} (hx : IsQuadratic x)
    (a b c d : ℤ) (hdet : IsUnit (a * d - b * c))
    (hxy : ((c : ℝ) * x + (d : ℝ)) * y = (a : ℝ) * x + (b : ℝ)) :
    IsQuadratic y ∧ disc y = disc x := by
  obtain ⟨h, hdisc⟩ := QuadraticDiscriminant.invariant hx a b c d hdet hxy
  exact ⟨h, hdisc.symm⟩

theorem disc_eq_of_isEquivalent {γ₁ γ₂ : ℝ} (h₁ : IsQuadratic γ₁) (h₂ : IsQuadratic γ₂)
    (h : Complex.IsEquivalent (γ₁ : ℂ) (γ₂ : ℂ)) : disc γ₁ = disc γ₂ := by
  have hpoly (x : ℝ) : minpoly ℚ (x : ℂ) = minpoly ℚ x :=
    minpoly.algebraMap_eq Complex.ofReal_injective x
  have hdisc (x : ℝ) : Complex.quadraticNumberDisc (x : ℂ) = disc x := by
    simp only [Complex.quadraticNumberDisc, Complex.quadraticDiscScale,
      Complex.quadraticDiscCoeff, disc, discScale, discCoeff, hpoly]
  rw [← hdisc γ₁, ← hdisc γ₂]
  apply Complex.quadraticNumberDisc_eq_of_isEquivalent _ _ h
  · change (minpoly ℚ (γ₁ : ℂ)).natDegree = 2
    rw [hpoly]
    exact h₁
  · change (minpoly ℚ (γ₂ : ℂ)).natDegree = 2
    rw [hpoly]
    exact h₂

theorem disc_add_one {γ : ℝ} (h : IsQuadratic γ) : disc (γ + 1) = disc γ := by
  exact (quadratic_disc_of_unimodular h 1 1 0 1 (by norm_num) (by simp)).2

theorem disc_neg {γ : ℝ} (h : IsQuadratic γ) : disc (-γ) = disc γ := by
  exact (quadratic_disc_of_unimodular h (-1) 0 0 1 (by norm_num) (by simp)).2

theorem disc_inv_neg {γ : ℝ} (h : IsQuadratic γ) : disc (-1 / γ) = disc γ := by
  have hne : γ ≠ 0 := by
    intro he
    exact QuadraticDiscriminant.notRat h ⟨0, by simp [he]⟩
  exact (quadratic_disc_of_unimodular h 0 (-1) 1 0 (by norm_num) (by
    push_cast
    simp [mul_div_cancel₀ _ hne])).2

end RealQuadratic
