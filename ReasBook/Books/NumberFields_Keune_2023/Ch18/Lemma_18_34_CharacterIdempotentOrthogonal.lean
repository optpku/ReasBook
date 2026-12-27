/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Definition_18_40_CharacterIdempotent
public import Mathlib.RingTheory.Idempotents

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in
open Classical in

theorem characterIdempotent_mul_eq {G : Type u} [Group G] [Fintype G] [IsMulCommutative G]
    (χ η : G →* ℂˣ) :
    characterIdempotent χ * characterIdempotent η = if χ = η then characterIdempotent χ else 0 := by
  classical
  have hconv (g : G) :
      (characterIdempotent χ * characterIdempotent η).coeff g =
        ((Nat.card G : ℂ)⁻¹ * (η g : ℂ)⁻¹ * (Nat.card G : ℂ)⁻¹) *
          ∑ h : G, (η h : ℂ) * (χ h : ℂ)⁻¹ := by
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      simp [characterIdempotent_coeff, mul_inv_rev]
      ring
    · simp
  by_cases he : χ = η
  · subst η
    rw [if_pos rfl]
    have hn : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hs : (∑ h : G, (χ h : ℂ) * (χ h : ℂ)⁻¹) = (Nat.card G : ℂ) := by
      calc
        _ = ∑ _h : G, (1 : ℂ) := by
          apply Finset.sum_congr rfl
          intro h _
          exact mul_inv_cancel₀ (χ h).ne_zero
        _ = _ := by simp [Nat.card_eq_fintype_card]
    apply MonoidAlgebra.ext
    try apply Finsupp.ext
    intro g
    rw [hconv, hs, mul_assoc, inv_mul_cancel₀ hn, mul_one]
    simpa using (characterIdempotent_coeff χ g).symm
  · rw [if_neg he]
    obtain ⟨k, hk⟩ : ∃ k : G, χ k ≠ η k := by
      by_contra! h
      exact he (MonoidHom.ext h)
    let t (h : G) : ℂ := (η h : ℂ) * (χ h : ℂ)⁻¹
    have hk' : t k ≠ 1 := by
      unfold t
      rw [← div_eq_mul_inv]
      intro h
      have e := (div_eq_iff (χ k).ne_zero).mp h
      rw [one_mul] at e
      exact hk (Units.ext e.symm)
    have ht : t k * (∑ h : G, t h) = ∑ h : G, t h := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ h : G, t ((Equiv.mulLeft k) h) := by
          apply Finset.sum_congr rfl
          intro h _
          change t k * t h = t (k * h)
          simp [t, mul_inv_rev]
          ring
        _ = _ := Equiv.sum_comp (Equiv.mulLeft k) t
    have hs : (∑ h : G, t h) = 0 := by
      have hz : (t k - 1) * (∑ h : G, t h) = 0 := by
        rw [sub_mul, ht, one_mul, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hk')
    unfold t at hs
    apply MonoidAlgebra.ext
    try apply Finsupp.ext
    intro g
    rw [hconv, hs, mul_zero]
    rfl

theorem characterIdempotent_mul_self {G : Type u} [Group G] [Fintype G] [IsMulCommutative G]
    (χ : G →* ℂˣ) : characterIdempotent χ * characterIdempotent χ = characterIdempotent χ := by
  classical
  rw [characterIdempotent_mul_eq, if_pos rfl]

end NumberField
