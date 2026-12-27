/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Remark_9_4
public import NumberFields_Keune_2023.Ch9.Lemma_9_5_Compositum
public import NumberFields_Keune_2023.Ch9.Lemma_9_2
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-! # Lemma 9.4 · Keune, *Number Fields* -/

@[expose] public section

open NumberField

namespace NFUnique

universe u v

lemma away_hom (K : Type u) (L : Type v)
    [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →ₐ[ℚ] L) (p : ℕ) (h : Away L p) : Away K p := by
  letI := f.toRingHom.toAlgebra
  intro q hq hqp
  apply (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hq)).mp
  have hL : ¬ (q : ℤ) ∣ NumberField.discr L :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
      (Nat.prime_iff_prime_int.mp hq)).mpr (h q hq hqp)
  intro hd
  exact hL (dvd_trans hd (NumberField.discr_dvd_discr K L))

lemma away_sup (L : Type v) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) (F E : IntermediateField ℚ L)
    (hF : Away F p) (hE : Away E p) (hs : F ⊔ E = ⊤) : Away L p := by
  have hSup : Away (↥(F ⊔ E)) p := by
    intro q hq hqp
    apply (unr_iff L (F ⊔ E) q hq).mpr
    intro P hP
    rw [IntermediateField.fixingSubgroup_sup]
    exact le_inf
      ((unr_iff L F q hq).mp (hF q hq hqp) P hP)
      ((unr_iff L E q hq).mp (hE q hq hqp) P hP)
  rw [hs] at hSup
  let e : (⊤ : IntermediateField ℚ L) ≃ₐ[ℚ] L :=
    IntermediateField.topEquiv
  exact away_hom L (↥(⊤ : IntermediateField ℚ L))
    e.symm.toAlgHom p hSup

end NFUnique

open NFUnique
universe u v
set_option backward.isDefEq.respectTransparency false

namespace NumberFieldText.Ch9

set_option maxHeartbeats 1700000 in
/-- The unique abelian degree-p field ramified only at p is the degree-p
subfield of the cyclotomic field of conductor p². -/
theorem exists_cyclotomic_subfield_unique_onlyPrimeRamifies
    (p : ℕ) [Fact p.Prime] [NeZero p] (hp : Odd p) :
    ∃ E : IntermediateField ℚ (CyclotomicField (p ^ 2) ℚ),
      Module.finrank ℚ E = p ∧ IsAbelianGalois ℚ E ∧ onlyPrimeRamifies E p ∧
      ∀ (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K],
        Module.finrank ℚ K = p → onlyPrimeRamifies K p → Nonempty (K ≃ₐ[ℚ] E) := by
  obtain ⟨E,hE,hAb,haway⟩ := cyclo_deg p hp
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  refine ⟨E,hE,hAb,only_of_away E p haway (by rw [hE]; exact hp1), ?_⟩
  intro K _ _ _ hK hRam
  obtain ⟨L, fL, nL, gL, A, B, ⟨a⟩, ⟨b⟩, hs⟩ := joint K E
  have hEq : A = B := by
    by_contra hne
    have hA : Module.finrank ℚ A = p := a.toLinearEquiv.finrank_eq.symm.trans hK
    have hB : Module.finrank ℚ B = p := b.toLinearEquiv.finrank_eq.symm.trans hE
    letI : IsAbelianGalois ℚ A := IsAbelianGalois.of_algHom a.symm.toAlgHom
    letI : IsAbelianGalois ℚ B := IsAbelianGalois.of_algHom b.symm.toAlgHom
    obtain ⟨hL,hd,hcy⟩ := comp_top L p A B hA hB hs hne
    have hu : Away K p := by
      intro q hq hne'
      exact Classical.byContradiction fun hr => hne' ((hRam q hq).mp hr)
    have ht := away_sup L p A B (away_hom A K a.symm.toAlgHom p hu)
      (away_hom B E b.symm.toAlgHom p haway) hs
    have hd1 : Module.finrank ℚ L ≠ 1 := by
      rw [hd]
      have := (Fact.out : p.Prime).two_le
      nlinarith
    exact hcy (isCyclic_gal_primeSquare_of_onlyPrimeRamifies L p hp hd
      (only_of_away L p ht hd1))
  subst B
  exact ⟨a.trans b.symm⟩

end NumberFieldText.Ch9
