/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_7_Unique
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import NumberFields_Keune_2023.Ch9.Proposition_9_7_Ramification
public import NumberFields_Keune_2023.Ch9.Proposition_9_7_Field

/-! # Proposition 9.7 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField
open NFUnique NFReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
lemma to_real_model (r : ℕ) (hr : 0 < r)
    (K : Type u) [Field K] [NumberField K] (hK : IsRealAbelianOfDegree K r)
    (hram : OnlyTwoRamifiesIn K) : Nonempty (K ≃ₐ[ℚ] realCyclotomicPow r) := by
  let E := realCyclotomicPow r
  obtain ⟨ka, kt, kd⟩ := hK
  obtain ⟨ea, et, ed⟩ := realCyclotomicPow_isRealAbelianOfDegree r hr
  have haway : Away E 2 := (realCyclotomicPow_onlyTwoRamifiesIn r hr).1
  obtain ⟨L, fL, nL, gL, A, B, ⟨a⟩, ⟨b⟩, hs⟩ := joint K E
  have ha : Module.finrank ℚ A = 2^r := a.toLinearEquiv.finrank_eq.symm.trans kd
  have hb : Module.finrank ℚ B = 2^r := b.toLinearEquiv.finrank_eq.symm.trans ed
  letI : IsAbelianGalois ℚ A := IsAbelianGalois.of_algHom a.symm.toAlgHom
  letI : IsAbelianGalois ℚ B := IsAbelianGalois.of_algHom b.symm.toAlgHom
  obtain ⟨hab, hc, hexp⟩ := comp_control L (2^r) A B ha hb hs
  have hu := away_sup L 2 A B (away_hom A K a.symm.toAlgHom 2 hram.1)
    (away_hom B E b.symm.toAlgHom 2 haway) hs
  letI : IsTotallyReal A.toSubfield := IsTotallyReal.ofRingEquiv a.toRingEquiv
  letI : IsTotallyReal B.toSubfield := IsTotallyReal.ofRingEquiv b.toRingEquiv
  have ht : IsTotallyReal L := by
    apply (maximalRealSubfield_eq_top_iff_isTotallyReal (K := L)).mp
    apply top_unique
    have h : A.toSubfield ⊔ B.toSubfield ≤ maximalRealSubfield L :=
      sup_le (IsTotallyReal.le_maximalRealSubfield A.toSubfield)
        (IsTotallyReal.le_maximalRealSubfield B.toSubfield)
    rwa [← IntermediateField.sup_toSubfield,hs,IntermediateField.top_toSubfield] at h
  rw [← pow_mul] at hc
  have hcy := cyclic_unique Gal(L/ℚ) (r*2) hc (unique_index L hu)
  obtain ⟨σ,hσ⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Gal(L/ℚ))).mp hcy
  have hd : Module.finrank ℚ L ∣ 2^r := by
    rw [← IsGalois.card_aut_eq_finrank, ← hσ]
    exact orderOf_dvd_of_pow_eq_one (hexp σ)
  have hge : 2^r ∣ Module.finrank ℚ L :=
    ⟨Module.finrank A L,by rw [← ha, Module.finrank_mul_finrank]⟩
  have he := Nat.dvd_antisymm hd hge
  have hAB : A = B := (intermediate_eq_top_of_finrank_eq L A _ (by positivity) ha he).trans
    (intermediate_eq_top_of_finrank_eq L B _ (by positivity) hb he).symm
  subst B
  exact ⟨a.trans b.symm⟩

set_option maxHeartbeats 2000000 in
theorem existsUnique_algEquiv_realCyclotomicPow_of_isRealAbelianOfDegree (r : ℕ) (hr : 0 < r)
    (K : Type u) [Field K] [NumberField K] (hK : IsRealAbelianOfDegree K r)
    (hram : OnlyTwoRamifiesIn K) :
    Nonempty (K ≃ₐ[ℚ] realCyclotomicPow r) ∧
      ∀ (L : Type u) [Field L] [NumberField L], IsRealAbelianOfDegree L r →
        OnlyTwoRamifiesIn L → Nonempty (K ≃ₐ[ℚ] L) :=
  by
    obtain ⟨a⟩ := to_real_model r hr K hK hram
    refine ⟨⟨a⟩, ?_⟩
    intro L _ _ hL hR
    obtain ⟨b⟩ := to_real_model r hr L hL hR
    exact ⟨a.trans b.symm⟩

theorem realCyclotomicPow_satisfies_source_hypotheses (r : ℕ) (hr : 0 < r) :
    IsRealAbelianOfDegree (realCyclotomicPow r) r ∧ OnlyTwoRamifiesIn (realCyclotomicPow r) :=
  ⟨realCyclotomicPow_isRealAbelianOfDegree r hr, realCyclotomicPow_onlyTwoRamifiesIn r hr⟩

end NumberField

end
