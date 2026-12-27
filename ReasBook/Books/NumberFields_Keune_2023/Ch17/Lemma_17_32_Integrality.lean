/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Definition_17_25
public import NumberFields_Keune_2023.Ch17.Notation_17_28
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Herbrand
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

variable {F : Type u} [Field F] {E : Type u} [Field E] [ValuativeRel E] [Algebra F E]
  [FiniteDimensional F E]

theorem psi_herbrandPhi_natCast_isInteger (v : ℕ) :
    ∃ k : ℤ, psi (herbrandPhiHomeomorph F E) (v : ℝ) = (k : ℝ) := by
  let e := herbrandPhiHomeomorph F E
  let x : ℝ := e.symm (v : ℝ)
  change ∃ k : ℤ, x = (k : ℝ)
  have hxv : herbrandPhi F E x = (v : ℝ) :=
    herbrandPhiHomeomorph_symm_apply F E (v : ℝ)
  have he (t : ℝ) : herbrandPhi F E t = e t := by
    have h : herbrandPhi F E (e.symm (e t)) = e t :=
      herbrandPhiHomeomorph_symm_apply F E (e t)
    rwa [e.symm_apply_apply] at h
  have hf (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 0) : e t = t :=
    (he t).symm.trans (herbrandPhi_of_mem_Icc_neg_one_zero F E t ht)
  have h0 : e 0 = 0 := hf 0 ⟨by norm_num, le_rfl⟩
  have hex : e x = (v : ℝ) := (he x).symm.trans hxv
  by_cases hv : v = 0
  · refine ⟨0, ?_⟩
    rw [Int.cast_zero]
    apply e.injective
    rw [hex, h0, hv, Nat.cast_zero]
  have hv' : (0 : ℝ) < (v : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hv
  have hx : 0 ≤ x := by
    apply (herbrandPhi_strictMono F E).le_iff_le.mp
    rw [hxv, he 0, h0]
    exact hv'.le
  let m : ℕ := ⌊x⌋₊
  have hI : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
    ⟨Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩
  have h := herbrandPhi_of_mem_Icc F E m x (by
    simpa only [Nat.cast_add, Nat.cast_one, Int.cast_natCast, Int.cast_add, Int.cast_one] using hI)
  rw [hxv] at h
  try simp only [← Nat.card_eq_fintype_card, Int.cast_natCast] at h
  try rw [← Nat.cast_sum] at h
  have aux (s d z : ℕ)
      (heq : (v : ℝ) = ((s : ℝ) + (x - (m : ℝ)) * (d : ℝ)) / (z : ℝ))
      (hdz : d ∣ z) (hds : d ∣ s) : ∃ k : ℤ, x = (k : ℝ) := by
    have hz : (z : ℝ) ≠ 0 := by
      intro hz'
      rw [hz', div_zero] at heq
      exact hv'.ne' heq
    obtain ⟨a, ha⟩ := hdz
    obtain ⟨b, hb⟩ := hds
    have hd : (d : ℝ) ≠ 0 := by
      intro hd'
      apply hz
      rw [ha, Nat.cast_mul, hd', zero_mul]
    have ht := (eq_div_iff hz).mp heq
    rw [ha, hb, Nat.cast_mul, Nat.cast_mul] at ht
    refine ⟨(m : ℤ) + (v : ℤ) * (a : ℤ) - (b : ℤ), ?_⟩
    push_cast
    apply mul_right_cancel₀ hd
    linear_combination -ht
  refine aux _ _ _ h ?_ ?_
  · apply Subgroup.card_dvd_of_le
    apply ramificationFiltration_antitone F E
    omega
  · apply Finset.dvd_sum
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).2
    apply Subgroup.card_dvd_of_le
    apply ramificationFiltration_antitone F E
    omega

theorem psi_herbrandPhi_natCast_nonneg (v : ℕ) :
    0 ≤ psi (herbrandPhiHomeomorph F E) (v : ℝ) := by
  let e := herbrandPhiHomeomorph F E
  change 0 ≤ e.symm (v : ℝ)
  have hv : (0 : ℝ) ≤ (v : ℝ) := by positivity
  have he (t : ℝ) : herbrandPhi F E t = e t := by
    have h : herbrandPhi F E (e.symm (e t)) = e t :=
      herbrandPhiHomeomorph_symm_apply F E (e t)
    rwa [e.symm_apply_apply] at h
  have hf (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 0) : e t = t :=
    (he t).symm.trans (herbrandPhi_of_mem_Icc_neg_one_zero F E t ht)
  have h0 : e 0 = 0 := hf 0 ⟨by norm_num, le_rfl⟩
  apply (herbrandPhi_strictMono F E).le_iff_le.mp
  rw [he 0, h0, he, e.apply_symm_apply]
  exact hv

theorem psi_herbrandPhi_natCast_floor_apply_eq (v : ℕ) :
    psi (herbrandPhiHomeomorph F E) (v : ℝ) =
      (⌊psi (herbrandPhiHomeomorph F E) (v : ℝ)⌋ : ℝ) := by
  obtain ⟨k, hk⟩ := psi_herbrandPhi_natCast_isInteger (F := F) (E := E) v
  have hf : ⌊(k : ℝ)⌋ = k := by
    apply Int.floor_eq_iff.mpr
    exact ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩
  rw [hk, hf]

theorem herbrandPhi_int_inv_le_of_apply_eq (ψ : ℝ → ℝ) :
    (∀ v : ℤ, -1 ≤ v → herbrandPhi F E (ψ v) = (v : ℝ) → -1 ≤ ψ v) ∧
      (∀ v : ℤ, 0 ≤ v → herbrandPhi F E (ψ v) = (v : ℝ) → 0 ≤ ψ v) := by
  let e := herbrandPhiHomeomorph F E
  have he (t : ℝ) : herbrandPhi F E t = e t := by
    have h : herbrandPhi F E (e.symm (e t)) = e t :=
      herbrandPhiHomeomorph_symm_apply F E (e t)
    rwa [e.symm_apply_apply] at h
  have hf (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 0) : e t = t :=
    (he t).symm.trans (herbrandPhi_of_mem_Icc_neg_one_zero F E t ht)
  have aux (x a : ℝ) (ha : -1 ≤ a) (ha0 : a ≤ 0) (hax : a ≤ e x) : a ≤ x := by
    apply (herbrandPhi_strictMono F E).le_iff_le.mp
    rw [he a, he x, hf a ⟨ha, ha0⟩]
    exact hax
  constructor
  · intro v hv h
    apply aux (ψ v) (-1) le_rfl (by norm_num)
    rw [← he, h]
    exact_mod_cast hv
  · intro v hv h
    apply aux (ψ v) 0 (by norm_num) le_rfl
    rw [← he, h]
    exact_mod_cast hv

theorem herbrandPhi_int_int_inv_floor_apply_eq (ψ : ℤ → ℤ)
    (hψ : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (ψ n) = (n : ℝ)) (n : ℤ) (hn : 0 ≤ n) :
    (ψ n : ℝ) = (⌊(herbrandPhiHomeomorph F E).symm (n : ℝ)⌋ : ℝ) := by
  let e := herbrandPhiHomeomorph F E
  have h : herbrandPhi F E (e.symm (e (ψ n : ℝ))) = e (ψ n : ℝ) :=
    herbrandPhiHomeomorph_symm_apply F E (e (ψ n : ℝ))
  rw [e.symm_apply_apply, hψ n (by omega)] at h
  have hinv : e.symm (n : ℝ) = (ψ n : ℝ) := by
    rw [h, e.symm_apply_apply]
  have hf : ⌊(ψ n : ℝ)⌋ = ψ n := by
    apply Int.floor_eq_iff.mpr
    exact ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩
  change (ψ n : ℝ) = (⌊e.symm (n : ℝ)⌋ : ℝ)
  rw [hinv, hf]

end Ramification

end NumberField
