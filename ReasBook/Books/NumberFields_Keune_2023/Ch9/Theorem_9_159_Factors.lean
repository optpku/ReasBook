/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Splitting
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

@[expose] public noncomputable section
namespace NFQuarter
open NumberField
open scoped NumberField Pointwise
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]

set_option maxHeartbeats 1800000 in
lemma cases_two (g e f : ℕ) (h : g * (e * f) = 2) :
    (e = 2 ∧ f = 1 ∧ g = 1) ∨ (e = 1 ∧ f = 1 ∧ g = 2) ∨ (e = 1 ∧ f = 2 ∧ g = 1) := by
  have hg := (Nat.dvd_prime Nat.prime_two).mp (show g ∣ 2 from ⟨e*f,h.symm⟩)
  have he := (Nat.dvd_prime Nat.prime_two).mp (show e ∣ 2 from ⟨g*f,by rw [← h]; ring⟩)
  have hf := (Nat.dvd_prime Nat.prime_two).mp (show f ∣ 2 from ⟨g*e,by rw [← h]; ring⟩)
  rcases hg with rfl|rfl <;> rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> norm_num at *

set_option maxHeartbeats 1800000 in
lemma factor {p N : ℕ} [hp : Fact p.Prime] [NeZero N] (hn : N = (4 * m).natAbs)
    (hm : m < 0) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) (ho : χ (-1) = -1)
    (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 ≠ 1) (s : ℂ) :
    ((1 - ((p ^ ((ratp p).inertiaDegIn (𝓞 K)):ℕ):ℂ)^(-s))⁻¹)^
      ((ratp p).primesOver (𝓞 K)).ncard =
      (1 - (p:ℂ)^(-s))⁻¹ * (1 - χ p * (p:ℂ)^(-s))⁻¹ := by
  have hr := ram_one (p := p) m x hx h
  have hs := split_one (p := p) m x hx h
  rcases cases_two _ _ _ (count_two K (p := p)) with ⟨he,hf,hnc⟩|⟨he,hf,hnc⟩|⟨he,hf,hnc⟩
  · have hd : (p:ℤ) ∣ 4*m := by by_contra e;rw [hr.mpr e] at he;contradiction
    have hc : χ p = 0 := by
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime,hp.out.coprime_iff_not_dvd,not_not,hn]
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    simp [hnc,hf,hc]
  · have hd := hr.mp he
    have hnz : (m:ZMod p) ≠ 0 := fun h0 => hd (dvd_mul_of_dvd_right
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0) _)
    rw [prime_val m hn hm χ hg ho hd,(quadraticChar_one_iff_isSquare hnz).mpr (hs.mp hf)]
    simp [hf,hnc,sq]
  · have hnq : ¬ IsSquare (m:ZMod p) := fun ha => by rw [hs.mpr ha] at hf;contradiction
    rw [prime_val m hn hm χ hg ho (hr.mp he),quadraticChar_neg_one_iff_not_isSquare.mpr hnq,
      hf,hnc,pow_one,sq,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,← mul_inv]
    push_cast
    congr 1
    ring

set_option maxHeartbeats 1800000 in
lemma zeta_eq {N : ℕ} [NeZero N] (hn : N = (4 * m).natAbs)
    (hm : m < 0) (χ : DirichletCharacter ℂ N) (hg : NFSign.Good χ) (ho : χ (-1) = -1)
    (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 ≠ 1) (s : ℝ) (hs : 1 < s) :
    dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction χ s := by
  have hh : 1 < (s:ℂ).re := hs
  rw [DirichletCharacter.LFunction_eq_LSeries χ hh]
  refine (grouped K s hs).unique (((riemannZeta_eulerProduct_hasProd hh).mul
    (DirichletCharacter.LSeries_eulerProduct_hasProd χ hh)).congr_fun ?_)
  intro p
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact factor (p := p.val) m hn hm χ hg ho x hx h s
end NFQuarter
