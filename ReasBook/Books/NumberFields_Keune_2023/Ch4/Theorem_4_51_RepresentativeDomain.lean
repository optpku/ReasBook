/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Modular

@[expose] public section

noncomputable section

open Complex hiding I
open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

namespace ModularGroup

def fdReps : Set ℍ :=
  {z | -(1 : ℝ) / 2 < z.re ∧ z.re ≤ (1 : ℝ) / 2 ∧ 1 ≤ normSq (z : ℂ) ∧
    (z.re < 0 → 1 < normSq (z : ℂ))}

theorem mem_fdReps_iff (z : ℍ) :
    z ∈ fdReps ↔
      -(1 : ℝ) / 2 < z.re ∧ z.re ≤ (1 : ℝ) / 2 ∧ 1 ≤ normSq (z : ℂ) ∧
        (z.re < 0 → 1 < normSq (z : ℂ)) := by
  rfl

theorem coe_fdReps :
    ((↑) '' fdReps : Set ℂ) =
      {z : ℂ | 0 < z.im ∧ -(1 : ℝ) / 2 < z.re ∧ z.re ≤ (1 : ℝ) / 2 ∧ 1 ≤ ‖z‖ ∧
        (z.re < 0 → 1 < ‖z‖)} := by
  have hm (w : ℍ) : w ∈ fdReps ↔ -(1 : ℝ) / 2 < w.re ∧ w.re ≤ (1 : ℝ) / 2 ∧ 1 ≤ ‖(w : ℂ)‖ ∧ (w.re < 0 → 1 < ‖(w : ℂ)‖) := by
    rw [mem_fdReps_iff, Complex.normSq_eq_norm_sq]
    have hn := norm_nonneg (w : ℂ)
    constructor
    · rintro ⟨hl, hu, hs, ht⟩
      refine ⟨hl, hu, by nlinarith, ?_⟩
      intro h
      specialize ht h
      nlinarith
    · rintro ⟨hl, hu, hs, ht⟩
      refine ⟨hl, hu, by nlinarith, ?_⟩
      intro h
      specialize ht h
      nlinarith
  apply Set.ext
  intro z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.im_pos, (hm w).mp hw⟩
  · rintro ⟨hi, hl, hu, hn, ht⟩
    refine ⟨⟨z, hi⟩, ?_, rfl⟩
    exact (hm ⟨z, hi⟩).mpr ⟨hl, hu, hn, ht⟩

theorem fdReps_subset_fd : fdReps ⊆ fd := by
  intro z hz
  obtain ⟨hl, hr, hn, _⟩ := (mem_fdReps_iff z).mp hz
  exact ⟨hn, abs_le.mpr ⟨by linarith, hr⟩⟩

theorem fdo_subset_fdReps : fdo ⊆ fdReps := by
  intro z hz
  change 1 < normSq (z : ℂ) ∧ |z.re| < (1 : ℝ) / 2 at hz
  obtain ⟨hl, hr⟩ := abs_lt.mp hz.2
  exact (mem_fdReps_iff z).mpr ⟨by linarith, hr.le, hz.1.le, fun _ => hz.1⟩

theorem I_mem_fdReps : (I : ℍ) ∈ fdReps := by
  rw [mem_fdReps_iff]
  norm_num [Complex.normSq_apply]

theorem ρ_notMem_fdReps : (ρ : ℍ) ∉ fdReps := by
  intro h
  have hl := ((mem_fdReps_iff ρ).mp h).1
  norm_num [← coe_re, ρ] at hl

theorem exists_mem_fdReps_orbit (z : ℍ) :
    ∃ w : ℍ, w ∈ fdReps ∧ w ∈ MulAction.orbit (SL(2, ℤ)) z := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  let w : ℍ := g • z
  change w ∈ fd at hg
  have hw : -(1 : ℝ) / 2 ≤ w.re ∧ w.re ≤ (1 : ℝ) / 2 ∧
      1 ≤ normSq (w : ℂ) := by
    change 1 ≤ normSq (w : ℂ) ∧ |w.re| ≤ (1 : ℝ) / 2 at hg
    exact ⟨by linarith [(abs_le.mp hg.2).1], (abs_le.mp hg.2).2, hg.1⟩
  obtain ⟨hl, hr, hn⟩ := hw
  by_cases h : w.re = -(1 : ℝ) / 2
  · have hre : (T • w).re = (1 : ℝ) / 2 := by
      rw [ModularGroup.re_T_smul, h]
      norm_num
    have hnorm : normSq ((T • w : ℍ) : ℂ) = normSq (w : ℂ) := by
      rw [UpperHalfPlane.modular_T_smul]
      simp [Complex.normSq_apply, h]
      ring
    refine ⟨T • w, ?_, T * g, mul_smul T g z⟩
    rw [mem_fdReps_iff, hre, hnorm]
    exact ⟨by norm_num, le_rfl, hn, fun hneg => by linarith⟩
  have hlt : -(1 : ℝ) / 2 < w.re := lt_of_le_of_ne hl (Ne.symm h)
  by_cases bad : w.re < 0 ∧ normSq (w : ℂ) = 1
  · obtain ⟨hneg, he⟩ := bad
    have hre : (S • w).re = -w.re := by
      change ((S • w : ℍ) : ℂ).re = -(w : ℂ).re
      rw [UpperHalfPlane.modular_S_smul]
      simp [Complex.inv_def, he]
    have hnorm : normSq ((S • w : ℍ) : ℂ) = 1 := by
      rw [UpperHalfPlane.modular_S_smul]
      simp [Complex.inv_def, he]
    refine ⟨S • w, ?_, S * g, mul_smul S g z⟩
    rw [mem_fdReps_iff, hre, hnorm]
    exact ⟨by linarith, by linarith, le_rfl, fun hneg' => by linarith⟩
  · refine ⟨w, (mem_fdReps_iff w).mpr ⟨hlt, hr, hn, ?_⟩, g, rfl⟩
    intro hneg
    exact lt_of_le_of_ne hn (fun he => bad ⟨hneg, he.symm⟩)

theorem eq_of_mem_fdReps_of_mem_orbit {w w' : ℍ} (hw : w ∈ fdReps) (hw' : w' ∈ fdReps)
    (h : w' ∈ MulAction.orbit (SL(2, ℤ)) w) : w' = w := by
  rcases h with ⟨g, hg⟩
  let a : ℝ := ↑(g.1 0 0)
  let b : ℝ := ↑(g.1 0 1)
  let c : ℝ := ↑(g.1 1 0)
  let d : ℝ := ↑(g.1 1 1)
  have hdet : a * d - b * c = 1 := by
    have e := g.2
    rw [Matrix.det_fin_two] at e
    dsimp only [a, b, c, d]
    exact_mod_cast e
  have hfrac : (w' : ℂ) = ((a : ℂ) * (w : ℂ) + b) / ((c : ℂ) * (w : ℂ) + d) := by
    rw [← hg]
    let G : SL(2, ℝ) := ⟨g.1.map (Int.castRingHom ℝ), by
      rw [Matrix.det_fin_two]
      exact hdet⟩
    change (↑((G : GL (Fin 2) ℝ) • w) : ℂ) = _
    simp [UpperHalfPlane.coe_smul, UpperHalfPlane.σ]
    rfl
  have hden : (c : ℂ) * (w : ℂ) + d ≠ 0 := by
    intro e
    have hi : c * w.im = 0 := by simpa using congrArg Complex.im e
    have hc := (mul_eq_zero.mp hi).resolve_right w.im_pos.ne'
    have hd : d = 0 := by simpa [hc] using e
    norm_num [hc, hd] at hdet
  have hmul := (eq_div_iff hden).mp hfrac
  have hr : w'.re * (c * w.re + d) - w'.im * (c * w.im) = a * w.re + b := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re hmul
  have hi : w'.re * (c * w.im) + w'.im * (c * w.re + d) = a * w.im := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im hmul
  have intSq (n : ℤ) (hn : (n : ℝ) ≠ 0) : 1 ≤ (n : ℝ) ^ 2 := by
    have hn' : n ≠ 0 := by exact_mod_cast hn
    have hp : 0 < n ^ 2 := sq_pos_of_ne_zero hn'
    have hq : 1 ≤ n ^ 2 := by omega
    exact_mod_cast hq
  obtain ⟨hl, hu, _, _⟩ := (mem_fdReps_iff w).mp hw
  obtain ⟨hl', hu', _, _⟩ := (mem_fdReps_iff w').mp hw'
  by_cases hc : c = 0
  · have had : a * d = 1 := by simpa [hc] using hdet
    have ha : a ≠ 0 := by intro e; simp [e] at had
    have hd : d ≠ 0 := by intro e; simp [e] at had
    have ha2 : 1 ≤ a ^ 2 := intSq (g.1 0 0) ha
    have hd1 : 1 ≤ d ^ 2 := intSq (g.1 1 1) hd
    have had2 : a ^ 2 * d ^ 2 = 1 := by rw [← mul_pow, had, one_pow]
    have hd2 : d ^ 2 = 1 := by
      nlinarith only [hd1, had2, mul_le_mul_of_nonneg_right ha2 (sq_nonneg d)]
    have had' : a = d := by
      apply mul_right_cancel₀ hd
      rw [had, ← sq, hd2]
    rw [hc, had'] at hr hi
    have him : w'.im = w.im := by
      apply mul_right_cancel₀ hd
      linarith
    have hre : w'.re - w.re = b * d := by
      linear_combination d * hr - (w'.re - w.re) * hd2
    have hb : b = 0 := by
      by_contra hb
      have hb2 : 1 ≤ b ^ 2 := intSq (g.1 0 1) hb
      have hs : 1 ≤ (w'.re - w.re) ^ 2 := by
        rw [hre, mul_pow, hd2, mul_one]
        exact hb2
      have hp : 0 < 1 - (w'.re - w.re) := by linarith
      have hq : 0 < 1 + (w'.re - w.re) := by linarith
      nlinarith only [hs, mul_pos hp hq]
    have hrr : w'.re = w.re := by rw [hb, zero_mul] at hre; linarith
    exact UpperHalfPlane.ext_re_im hrr him
  have hc2 : c ^ 2 = 1 ∨ 2 ≤ c ^ 2 := by
    have hp : 1 ≤ c ^ 2 := intSq (g.1 1 0) hc
    have hq : 1 ≤ (g.1 1 0) ^ 2 := by
      unfold c at hp
      exact_mod_cast hp
    rcases eq_or_lt_of_le hq with e | e
    · left
      unfold c
      exact_mod_cast e.symm
    · have he : 2 ≤ (g.1 1 0) ^ 2 := by omega
      right
      unfold c
      exact_mod_cast he
  have bound (u : ℍ) (hu₀ : u ∈ fdReps) (e : ℝ) (he : e = 0 ∨ 1 ≤ e ^ 2) :
      1 ≤ (c * u.re + e) ^ 2 + (c * u.im) ^ 2 ∧
      ((c * u.re + e) ^ 2 + (c * u.im) ^ 2 ≤ 1 → 0 ≤ u.re ∧ c ^ 2 = 1) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_fdReps_iff u).mp hu₀
    have hs : normSq (u : ℂ) = u.re ^ 2 + u.im ^ 2 := by
      simp [Complex.normSq_apply, pow_two]
    rw [hs] at h₃ h₄
    have hx : u.re ^ 2 ≤ 1 / 4 := by nlinarith
    rcases hc2 with h | h
    · have hxx : (c * u.re) ^ 2 = u.re ^ 2 := by rw [mul_pow, h, one_mul]
      have hyy : (c * u.im) ^ 2 = u.im ^ 2 := by rw [mul_pow, h, one_mul]
      have hxe : u.re ^ 2 ≤ (c * u.re + e) ^ 2 := by
        rcases he with rfl | he
        · simpa only [add_zero] using hxx.symm.le
        · nlinarith only [hxx, hx, he, sq_nonneg (2 * (c * u.re) + e)]
      rw [hyy]
      refine ⟨by linarith, fun hh => ⟨?_, h⟩⟩
      by_contra! hn
      specialize h₄ hn
      linarith
    · have hy : 3 / 4 ≤ u.im ^ 2 := by linarith
      have hbig : 1 < (c * u.re + e) ^ 2 + (c * u.im) ^ 2 := by
        nlinarith only [hy, mul_le_mul_of_nonneg_right h (sq_nonneg u.im), sq_nonneg (c * u.re + e)]
      exact ⟨hbig.le, fun hh => False.elim (hbig.not_ge hh)⟩
  have hd₀ : d = 0 ∨ 1 ≤ d ^ 2 := by
    by_cases e : d = 0
    · exact Or.inl e
    · exact Or.inr (intSq (g.1 1 1) e)
  have ha₀ : -a = 0 ∨ 1 ≤ (-a) ^ 2 := by
    by_cases e : a = 0
    · exact Or.inl (by simp [e])
    · right
      rw [neg_sq]
      exact intSq (g.1 0 0) e
  have D := bound w hw d hd₀
  have E := bound w' hw' (-a) ha₀
  simp only [← sub_eq_add_neg] at E
  have hy : w.im = w'.im * ((c * w.re + d) ^ 2 + (c * w.im) ^ 2) := by
    linear_combination c * w.im * hr - (c * w.re + d) * hi - w.im * hdet
  have hy' : w'.im = w.im * ((c * w'.re - a) ^ 2 + (c * w'.im) ^ 2) := by
    linear_combination c * w'.im * hr - (c * w'.re - a) * hi - w'.im * hdet
  have him : w'.im = w.im := by
    apply le_antisymm
    · have h₁ := mul_le_mul_of_nonneg_left D.1 w'.im_pos.le
      rwa [mul_one, ← hy] at h₁
    · have h₂ := mul_le_mul_of_nonneg_left E.1 w.im_pos.le
      rwa [mul_one, ← hy'] at h₂
  obtain ⟨hx, hc1⟩ := D.2 (by
    by_contra! hbig
    have ht := mul_lt_mul_of_pos_left hbig w'.im_pos
    rw [mul_one, ← hy] at ht
    exact ht.ne him)
  have hx' : 0 ≤ w'.re := (E.2 (by
    by_contra! hbig
    have ht := mul_lt_mul_of_pos_left hbig w.im_pos
    rw [mul_one, ← hy'] at ht
    exact ht.ne him.symm)).1
  have hsum : c * (w.re + w'.re) = a - d := by
    apply mul_right_cancel₀ w.im_pos.ne'
    rw [him] at hi
    linarith
  have hrr : w'.re = w.re := by
    by_cases he : a - d = 0
    · have hz := (mul_eq_zero.mp (hsum.trans he)).resolve_left hc
      linarith
    · have hs : 1 ≤ (a - d) ^ 2 := by
        have ht := intSq (g.1 0 0 - g.1 1 1)
        rw [Int.cast_sub] at ht
        exact ht he
      rw [← hsum, mul_pow, hc1, one_mul] at hs
      have hlow : 1 ≤ w.re + w'.re := by
        by_contra! hlt
        have hp : 0 < 1 - (w.re + w'.re) := by linarith
        have hq : 0 < 1 + (w.re + w'.re) := by linarith
        nlinarith only [hs, mul_pos hp hq]
      linarith
  exact UpperHalfPlane.ext_re_im hrr him

theorem bijective_quotientMk_fdReps :
    Function.Bijective
      (fun w : fdReps =>
        (Quotient.mk'' (w : ℍ) : MulAction.orbitRel.Quotient (SL(2, ℤ)) ℍ)) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply eq_of_mem_fdReps_of_mem_orbit y.property x.property
    change Quotient.mk (MulAction.orbitRel (SL(2, ℤ)) ℍ) (x : ℍ) = Quotient.mk (MulAction.orbitRel (SL(2, ℤ)) ℍ) (y : ℍ) at h
    exact Quotient.exact h
  · intro q
    refine Quotient.inductionOn q ?_
    intro z
    obtain ⟨w, hw, hwz⟩ := exists_mem_fdReps_orbit z
    refine ⟨⟨w, hw⟩, ?_⟩
    change Quotient.mk (MulAction.orbitRel (SL(2, ℤ)) ℍ) w = Quotient.mk (MulAction.orbitRel (SL(2, ℤ)) ℍ) z
    exact Quotient.sound hwz

end ModularGroup
