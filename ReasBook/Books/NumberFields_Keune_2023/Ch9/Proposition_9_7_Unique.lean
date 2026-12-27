/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Lemma_9_5
public import NumberFields_Keune_2023.Ch9.Lemma_9_6
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Rat.Lemmas

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace NFReal

open IntermediateField
open scoped IsMulCommutative

lemma intermediate_eq_top_of_finrank_eq
    (L : Type*) [Field L] [NumberField L]
    (F : IntermediateField ℚ L) (p : ℕ) (hp : 0 < p)
    (hF : Module.finrank ℚ F = p)
    (hL : Module.finrank ℚ L = p) : F = ⊤ := by
  have ht := Module.finrank_mul_finrank ℚ F L
  rw [hF, hL] at ht
  rw [← IntermediateField.finrank_eq_one_iff_eq_top]
  apply Nat.mul_left_cancel hp
  simpa using ht

set_option maxHeartbeats 1400000 in
lemma comp_control
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ)
    (F E : IntermediateField ℚ L)
    [IsAbelianGalois ℚ F] [IsAbelianGalois ℚ E]
    (hF : Module.finrank ℚ F = p)
    (hE : Module.finrank ℚ E = p)
    (hs : F ⊔ E = ⊤) :
    IsAbelianGalois ℚ L ∧ Nat.card Gal(L/ℚ) ∣ p^2 ∧
    (∀ σ : Gal(L/ℚ), σ ^ p = 1) := by
  classical
  let rF : Gal(L/ℚ) →* Gal(F/ℚ) := AlgEquiv.restrictNormalHom F
  let rE : Gal(L/ℚ) →* Gal(E/ℚ) := AlgEquiv.restrictNormalHom E
  let ρ : Gal(L/ℚ) →* Gal(F/ℚ) × Gal(E/ℚ) := rF.prod rE
  have hkF : rF.ker = F.fixingSubgroup := by
    exact IntermediateField.restrictNormalHom_ker F
  have hkE : rE.ker = E.fixingSubgroup := by
    exact IntermediateField.restrictNormalHom_ker E
  have hker : ρ.ker = ⊥ := by
    calc
      ρ.ker = rF.ker ⊓ rE.ker := by
        ext σ
        simp only [MonoidHom.mem_ker, Subgroup.mem_inf]
        change (rF σ, rE σ) = (1, 1) ↔ rF σ = 1 ∧ rE σ = 1
        exact Prod.mk.injEq _ _ _ _ |>.to_iff
      _ = F.fixingSubgroup ⊓ E.fixingSubgroup := by rw [hkF, hkE]
      _ = (F ⊔ E).fixingSubgroup := by
        rw [IntermediateField.fixingSubgroup_sup]
      _ = ⊥ := by rw [hs, IntermediateField.fixingSubgroup_top]
  have hinj : Function.Injective ρ :=
    ρ.ker_eq_bot_iff.mp hker
  have hcomm : IsMulCommutative Gal(L/ℚ) := by
    constructor
    constructor
    intro σ τ
    apply hinj
    rw [map_mul, map_mul, mul_comm]
  have hab : IsAbelianGalois ℚ L :=
    { toIsGalois := inferInstance
      toIsMulCommutative := hcomm }
  have hcF : Nat.card Gal(F/ℚ) = p := by
    rw [IsGalois.card_aut_eq_finrank, hF]
  have hcE : Nat.card Gal(E/ℚ) = p := by
    rw [IsGalois.card_aut_eq_finrank, hE]
  have hcL : Nat.card Gal(L/ℚ) = Module.finrank ℚ L :=
    IsGalois.card_aut_eq_finrank ℚ L
  have hd₂ : Module.finrank ℚ L ∣ p ^ 2 := by
    have hrange : Nat.card Gal(L/ℚ) = Nat.card ρ.range := by
      exact Nat.card_congr (Equiv.ofInjective ρ hinj)
    have hd : Nat.card ρ.range ∣ Nat.card (Gal(F/ℚ) × Gal(E/ℚ)) :=
      ρ.range.card_subgroup_dvd_card
    rw [← hrange, hcL, Nat.card_prod, hcF, hcE] at hd
    simpa only [pow_two] using hd
  have hexp : ∀ σ : Gal(L/ℚ), σ ^ p = 1 := by
    intro σ
    apply hinj
    rw [map_pow, map_one]
    have hpowF : (rF σ) ^ p = 1 := by
      rw [← hcF]
      exact pow_card_eq_one'
    have hpowE : (rE σ) ^ p = 1 := by
      rw [← hcE]
      exact pow_card_eq_one'
    change (rF σ, rE σ) ^ p = (1, 1)
    apply Prod.ext
    · simpa using hpowF
    · simpa using hpowE
  exact ⟨hab, by rw [hcL]; exact hd₂, hexp⟩

end NFReal

namespace NFReal
open scoped IsMulCommutative
set_option maxHeartbeats 1400000 in
lemma cyclic_unique (G : Type*) [Group G] [IsMulCommutative G] [Finite G]
    (k : ℕ) (hk : Nat.card G ∣ 2 ^ k)
    (hu : ∀ H J : Subgroup G, H.index = 2 → J.index = 2 → H = J) :
    IsCyclic G := by
  classical
  have extend (H : Subgroup G) (hne : H ≠ ⊤) :
      ∃ J : Subgroup G, J.index = 2 ∧ H ≤ J := by
    obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (H.index_dvd_card.trans hk)
    cases n with
    | zero => exact (hne (H.index_eq_one.mp (by simpa using hn))).elim
    | succ m =>
      have hc : Nat.card (G ⧸ H) = 2 ^ (m+1) := hn
      obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := G ⧸ H) 2
        (n := m) (by rw [hc]; exact pow_dvd_pow _ (Nat.le_succ _))
      refine ⟨S.comap (QuotientGroup.mk' H), ?_, ?_⟩
      · rw [S.index_comap_of_surjective (QuotientGroup.mk'_surjective H)]
        have hx := S.index_mul_card
        rw [hS,hc,pow_succ'] at hx
        exact Nat.mul_right_cancel (by positivity) hx
      · intro a ha
        change (a : G ⧸ H) ∈ S
        rw [(QuotientGroup.eq_one_iff a).mpr ha]
        exact S.one_mem
  by_cases ht : (⊥ : Subgroup G) = ⊤
  · exact ⟨1, fun x => (show (⊥ : Subgroup G) ≤ Subgroup.zpowers 1 from bot_le)
      (by rw [ht]; exact Subgroup.mem_top x)⟩
  obtain ⟨J,hJ,_⟩ := extend ⊥ ht
  have hne : J ≠ ⊤ := by intro he; rw [he,Subgroup.index_top] at hJ; contradiction
  obtain ⟨g,hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  refine ⟨g, fun x => ?_⟩
  change x ∈ Subgroup.zpowers g
  by_contra hx
  obtain ⟨M,hM,hgM⟩ := extend (Subgroup.zpowers g)
    (by intro h; rw [h] at hx; exact hx (Subgroup.mem_top _))
  rw [hu M J hM hJ] at hgM
  exact hg.2 (hgM (Subgroup.mem_zpowers g))
end NFReal

namespace NFReal
open IntermediateField NumberField
set_option maxHeartbeats 1400000 in
lemma unique_index (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    [IsTotallyReal L] (hu : NFUnique.Away L 2)
    (H J : Subgroup Gal(L/ℚ)) (hh : H.index = 2) (hj : J.index = 2) : H = J := by
  have degree (U : Subgroup Gal(L/ℚ)) (hi : U.index = 2) :
      Module.finrank ℚ (fixedField U) = 2 := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := U))
    rw [← hi, U.index_mul_card, IsGalois.card_aut_eq_finrank,
      ← finrank_fixedField_eq_card U, Module.finrank_mul_finrank]
  have root (F : IntermediateField ℚ L) (hf : Module.finrank ℚ F = 2) :
      ∃ x : L, x ∈ F ∧ x^2 = 8 := by
    letI : Algebra.IsQuadraticExtension ℚ F := ⟨hf⟩
    have hF : CountNotUnramifiedIn F := NFUnique.away_hom F L F.val 2 hu
    have hd := discr_eq_eight_of_countNotUnramifiedIn F hF (IsTotallyReal.of_algebra F L)
    obtain ⟨x,hx,_⟩ := quadratic_disc_witness F hF
    have he : x^2 = (8:F) := by rw [hx,hd]; norm_num
    have h8 : F.val 8 = (8:L) := by simpa only [Nat.cast_ofNat] using map_natCast F.val 8
    exact ⟨F.val x,x.2,by rw [← map_pow, he, h8]⟩
  have dh := degree H hh
  have dj := degree J hj
  obtain ⟨x,hx,hx8⟩ := root _ dh
  obtain ⟨y,hy,hy8⟩ := root _ dj
  have hxy : x ∈ fixedField J := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx8.trans hy8.symm) with e|e
    · rwa [e]
    · rw [e]; exact (fixedField J).neg_mem hy
  let T := fixedField H ⊓ fixedField J
  have hne : T ≠ ⊥ := by
    intro hbot
    have hxT : x ∈ T := ⟨hx,hxy⟩
    rw [hbot, IntermediateField.mem_bot] at hxT
    obtain ⟨q,hq⟩ := hxT
    have hq8 : q*q = (↑(8:ℕ):ℚ) := by
      apply (algebraMap ℚ L).injective
      rw [map_mul,hq,← pow_two,hx8,map_natCast]
      norm_num
    have hs := Rat.isSquare_natCast_iff.mp (show IsSquare (↑(8:ℕ):ℚ) from ⟨q,hq8.symm⟩)
    obtain ⟨n,hn⟩ := hs
    by_cases h : n ≤ 2 <;> nlinarith
  have ht : 2 ≤ Module.finrank ℚ T := by
    have hp : 0 < Module.finrank ℚ T := Module.finrank_pos
    have hn : Module.finrank ℚ T ≠ 1 := mt IntermediateField.finrank_eq_one_iff.mp hne
    omega
  have htH : T = fixedField H := IntermediateField.eq_of_le_of_finrank_le inf_le_left (dh ▸ ht)
  have htJ : T = fixedField J := IntermediateField.eq_of_le_of_finrank_le inf_le_right (dj ▸ ht)
  simpa only [fixingSubgroup_fixedField] using congrArg
    (fun F : IntermediateField ℚ L => F.fixingSubgroup) (htH.symm.trans htJ)
end NFReal
