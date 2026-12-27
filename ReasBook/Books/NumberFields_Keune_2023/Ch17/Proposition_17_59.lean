/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Remark_7_6
public import NumberFields_Keune_2023.Ch6.Proposition_6_41
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.FractionalIdeal.Extended

/-! # Proposition 17.22 · Keune, *Number Fields* -/

@[expose] public section

open IsDedekindDomain NumberFieldText.Ch7
open scoped nonZeroDivisors
noncomputable section

private theorem clear_denominator
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
    (P : Set (HeightOneSpectrum R)) (p : HeightOneSpectrum R) (hp : p ∈ P)
    (x : localizationAt (aboveHeightOne (S := S) P) L) :
    ∃ r : R, r ∉ p.asIdeal ∧ ∃ s : S, algebraMap R L r * (x : L) = algebraMap S L s := by
  letI := IsIntegralClosure.isIntegral_algebra (R := R) (A := S) L
  letI : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
  letI : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree R L
  letI : FaithfulSMul R S := inferInstance
  let D : Ideal S :=
    { carrier := {d : S | algebraMap S L d * (x : L) ∈ (algebraMap S L).range}
      zero_mem' := by simp
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, add_mul, ha, hb]⟩
      smul_mem' := fun a d ⟨b, hb⟩ => ⟨a * b, by
        change algebraMap S L (a * b) = algebraMap S L (a * d) * (x : L)
        rw [map_mul, map_mul, hb, mul_assoc]⟩ }
  have hnot : ¬ (D.comap (algebraMap R S)) ≤ p.asIdeal := by
    intro h
    obtain ⟨Q, hD, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal D h
    have hQne : Q ≠ ⊥ := by
      intro hz
      rw [hz, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R S)] at hQp
      exact p.ne_bot hQp.symm
    let q : HeightOneSpectrum S := ⟨Q, hQ, hQne⟩
    have hq : q ∈ aboveHeightOne (S := S) P := ⟨p, hp, ⟨hQp.symm⟩⟩
    obtain ⟨n, d, hd⟩ := q.exists_primeCompl_mul_eq_of_integer (x : L)
      (Set.integer_valuation_le_one _ L x (by simpa using hq))
    apply d.property
    apply hD
    change algebraMap S L (d : S) * (x : L) ∈ (algebraMap S L).range
    exact ⟨n, by simpa [mul_comm] using hd.symm⟩
  obtain ⟨r, hr, hrp⟩ := Set.not_subset.mp hnot
  obtain ⟨s, hs⟩ := hr
  exact ⟨r, hrp, s, by simpa only [IsScalarTower.algebraMap_apply R S L] using hs.symm⟩

private theorem mem_span_of_local_denominators
    {R K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra R L] (P : Set (HeightOneSpectrum R))
    [Algebra (localizationAt P K) L] [IsScalarTower R (localizationAt P K) L]
    (Y : Submodule R L) (x : L)
    (h0 : ∃ r : R, r ≠ 0 ∧ r • x ∈ Y)
    (hlocal : ∀ p ∈ P, ∃ r : R, r ∉ p.asIdeal ∧ r • x ∈ Y) :
    x ∈ Submodule.span (localizationAt P K) (Y : Set L) := by
  let A := localizationAt P K
  let D : Ideal R := Y.comap (LinearMap.toSpanSingleton R L x)
  have hD : D ≠ ⊥ := by
    obtain ⟨r, hr, hrY⟩ := h0
    intro h
    exact hr (show r ∈ (⊥ : Ideal R) by simpa only [← h] using (show r ∈ D from hrY))
  have hone : (1 : A) ∈ D.map (algebraMap R A) := by
    apply (mem_map_localizationAt_iff P K D hD _).2
    intro p hp
    obtain ⟨r, hr, hrY⟩ := hlocal p hp
    have hval : p.valuation K (algebraMap R K r) ≤ p.idealValuation D := by
      rw [p.valuation_of_algebraMap, HeightOneSpectrum.idealValuation,
        HeightOneSpectrum.intValuation_le_pow_iff_mem]
      exact Ideal.dvd_iff_le.mp (pow_dvd_of_le_multiplicity le_rfl) (show r ∈ D from hrY)
    rw [p.valuation_of_algebraMap, (p.intValuation_eq_one_iff_mem_primeCompl r).mpr hr] at hval
    simpa using hval
  let E : Ideal A := (Submodule.span A (Y : Set L)).comap (LinearMap.toSpanSingleton A L x)
  have hle : D.map (algebraMap R A) ≤ E := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change algebraMap R A r • x ∈ Submodule.span A (Y : Set L)
    rw [algebraMap_smul]
    exact Submodule.subset_span (show r • x ∈ Y from hr)
  have h := hle hone
  change (1 : A) • x ∈ Submodule.span A (Y : Set L) at h
  simpa using h

private theorem exists_base_multiple
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L] (x : L) :
    ∃ r : R, r ≠ 0 ∧ ∃ s : S, r • x = algebraMap S L s := by
  obtain ⟨r, hr⟩ := IsIntegral.exists_multiple_integral_of_isLocalization R⁰ x
    (Algebra.IsIntegral.isIntegral (R := K) x)
  obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp hr
  exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp r.property, s, hs.symm⟩

namespace NumberFieldText.Ch17

theorem different_semilocalization_eq_extension
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
    [Module.IsTorsionFree R S]
    (P : Set (HeightOneSpectrum R)) :
    let Rₚ := localizationAt P K
    let S_Q := localizationAt (aboveHeightOne (S := S) P) L
    ∀ [IsIntegrallyClosed Rₚ] [IsDedekindDomain S_Q] [Algebra Rₚ S_Q] [Module.IsTorsionFree Rₚ S_Q],
      (∀ x : Rₚ, (algebraMap Rₚ S_Q x : L) = algebraMap K L (x : K)) →
      differentIdeal Rₚ S_Q = (differentIdeal R S).map (algebraMap S S_Q) := by
  classical
  dsimp only
  let A := localizationAt P K
  let B := localizationAt (aboveHeightOne (S := S) P) L
  intro _ _ _ _ hcompat
  letI : Algebra A L := inferInstance
  letI : IsScalarTower A K L := IsScalarTower.subalgebra R K L (localizationAt P K)
  letI : IsScalarTower R A L := IsScalarTower.subalgebra' R K L (localizationAt P K)
  letI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq (fun a => (hcompat a).symm)
  letI : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R B L := IsScalarTower.to₁₃₄ R S B L
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun a => by
    apply FaithfulSMul.algebraMap_injective B L
    rw [← IsScalarTower.algebraMap_apply R B L, ← IsScalarTower.algebraMap_apply A B L,
      ← IsScalarTower.algebraMap_apply R A L])
  letI : IsFractionRing A K := inferInstance
  letI : IsFractionRing B L := inferInstance
  have hs_span : ∀ x : B, (x : L) ∈ Submodule.span A ((algebraMap S L).range : Set L) := by
    intro x
    let Y : Submodule R L := LinearMap.range (IsScalarTower.toAlgHom R S L).toLinearMap
    change (x : L) ∈ Submodule.span A (Y : Set L)
    apply mem_span_of_local_denominators (K := K) (L := L) P Y (x : L)
    · obtain ⟨r, hr, s, hs⟩ := exists_base_multiple (R := R) (S := S) (K := K) (L := L) (x : L)
      exact ⟨r, hr, s, hs.symm⟩
    · intro p hp
      obtain ⟨r, hr, s, hs⟩ := clear_denominator (K := K) P p hp x
      refine ⟨r, hr, s, ?_⟩
      have hs' : r • (x : L) = algebraMap S L s := (Algebra.smul_def r (x : L)).trans hs
      exact hs'.symm
  have hspanB : Submodule.span A ((algebraMap S B).range : Set B) = ⊤ := by
    apply top_unique
    intro x hx
    let f : B →ₗ[A] L := (IsScalarTower.toAlgHom A B L).toLinearMap
    apply (Submodule.apply_mem_span_image_iff_mem_span (f := f) (x := x)
      (FaithfulSMul.algebraMap_injective B L)).mp
    have heq : f '' ((algebraMap S B).range : Set B) = (algebraMap S L).range := by
      ext y
      constructor
      · rintro ⟨z, ⟨s, rfl⟩, rfl⟩
        exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨algebraMap S B s, ⟨s, rfl⟩, rfl⟩
    rw [heq]
    exact hs_span x
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  obtain ⟨t, ht⟩ := Module.finite_def.mp (inferInstance : Module.Finite R S)
  let C₀ := Submodule.span A ((algebraMap S B) '' (t : Set S))
  have hC₀ : C₀ = ⊤ := by
    rw [← hspanB]
    apply le_antisymm
    · apply Submodule.span_mono
      exact Set.image_subset_range _ _
    · apply Submodule.span_le.mpr
      rintro _ ⟨s, rfl⟩
      have hs : s ∈ Submodule.span R (t : Set S) := by rw [ht]; trivial
      let g : S →ₗ[R] B := (IsScalarTower.toAlgHom R S B).toLinearMap
      have hh : Submodule.span R (t : Set S) ≤ (C₀.restrictScalars R).comap g := by
        apply Submodule.span_le.mpr
        intro z hz
        exact Submodule.subset_span ⟨z, hz, rfl⟩
      exact hh hs
  letI : Module.Finite A B := Module.finite_def.mpr ⟨t.image (algebraMap S B), by
    rw [Finset.coe_image]; exact hC₀⟩
  letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  letI : IsIntegralClosure B A L := IsIntegralClosure.of_isIntegrallyClosed B A L
  let C := FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L)
  let D := FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)
  have hCmem (x : L) : x ∈ C ↔ ∀ s : S, Algebra.trace K L (x * algebraMap S L s) ∈ (algebraMap R K).range := by
    rw [FractionalIdeal.mem_dual (show (1 : FractionalIdeal S⁰ L) ≠ 0 from one_ne_zero)]
    constructor
    · intro h s
      exact h _ ((FractionalIdeal.mem_one_iff S⁰).mpr ⟨s, rfl⟩)
    · intro h y hy
      obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff S⁰).mp hy
      exact h s
  have hDmem (x : L) : x ∈ D ↔ ∀ b : B, Algebra.trace K L (x * algebraMap B L b) ∈ (algebraMap A K).range := by
    rw [FractionalIdeal.mem_dual (show (1 : FractionalIdeal B⁰ L) ≠ 0 from one_ne_zero)]
    constructor
    · intro h s
      exact h _ ((FractionalIdeal.mem_one_iff B⁰).mpr ⟨s, rfl⟩)
    · intro h y hy
      obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff B⁰).mp hy
      exact h s
  have hsub : (C : Set L) ⊆ (D : Set L) := by
    intro x hx
    apply (hDmem x).2
    intro b
    let Q : Submodule A L :=
      ((1 : Submodule A K)).comap
        (((Algebra.trace K L).comp (LinearMap.mulLeft K x)).restrictScalars A)
    have hle : Submodule.span A ((algebraMap S L).range : Set L) ≤ Q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s, rfl⟩
      change Algebra.trace K L (x * algebraMap S L s) ∈ (1 : Submodule A K)
      rw [Submodule.mem_one]
      obtain ⟨r, hr⟩ := (hCmem x).1 hx s
      exact ⟨algebraMap R A r, by simpa [← IsScalarTower.algebraMap_apply] using hr⟩
    have hh := hle (hs_span b)
    change Algebra.trace K L (x * algebraMap B L b) ∈ (1 : Submodule A K) at hh
    exact Submodule.mem_one.mp hh
  have hlocal (x : L) (hx : x ∈ D) (p : HeightOneSpectrum R) (hp : p ∈ P) :
      ∃ r : R, r ∉ p.asIdeal ∧ r • x ∈ C := by
    have hvals (s : S) : p.valuation K (Algebra.trace K L (x * algebraMap S L s)) ≤ 1 := by
      obtain ⟨a, ha⟩ := (hDmem x).1 hx (algebraMap S B s)
      rw [← IsScalarTower.algebraMap_apply S B L] at ha
      rw [← ha]
      exact Set.integer_valuation_le_one _ K a (by simpa using hp)
    have hd (u : Finset S) : ∃ r : R, r ∉ p.asIdeal ∧ ∀ s ∈ u,
        algebraMap R K r * (Algebra.trace K L (x * algebraMap S L s)) ∈ (algebraMap R K).range := by
      induction u using Finset.induction_on with
      | empty => exact ⟨1, Ideal.IsPrime.one_notMem p.isPrime, by simp⟩
      | @insert s u hsu ih =>
        obtain ⟨r, hr, hr'⟩ := ih
        obtain ⟨z, d, hd⟩ := p.exists_primeCompl_mul_eq_of_integer _ (hvals s)
        refine ⟨r * d, fun h => (p.isPrime.mem_or_mem h).elim hr d.property, ?_⟩
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · refine ⟨r*z, ?_⟩
          rw [map_mul, map_mul, mul_assoc, mul_comm (algebraMap R K (d : R)), hd]
        · obtain ⟨z, hz⟩ := hr' w hw
          refine ⟨(d:R)*z, ?_⟩
          rw [mul_comm r, map_mul, map_mul, mul_assoc, ← hz]
    obtain ⟨r, hr, htr⟩ := hd t
    refine ⟨r, hr, (hCmem _).2 ?_⟩
    intro s
    let Q : Submodule R S :=
      ((1 : Submodule R K)).comap
        ((((Algebra.trace K L).comp (LinearMap.mulLeft K (r • x))).restrictScalars R).comp
          (IsScalarTower.toAlgHom R S L).toLinearMap)
    have hQ : Submodule.span R (t : Set S) ≤ Q := by
      apply Submodule.span_le.mpr
      intro z hz
      change Algebra.trace K L ((r • x) * algebraMap S L z) ∈ (1 : Submodule R K)
      rw [smul_mul_assoc, ← algebraMap_smul K r, map_smul, Submodule.mem_one]
      change algebraMap R K r * _ ∈ (algebraMap R K).range
      exact htr z hz
    exact (Submodule.mem_one.mp (hQ (show s ∈ Submodule.span R (t : Set S) by rw [ht]; trivial)))
  have hspanCD : Submodule.span B (C : Set L) = (D : Submodule B L) := by
    apply le_antisymm (Submodule.span_le.mpr hsub)
    intro x hx
    let Y := (C : Submodule S L).restrictScalars R
    have h₀ : ∃ r : R, r ≠ 0 ∧ r • x ∈ Y := by
      obtain ⟨r, hr, s, hs⟩ := exists_base_multiple (R := R) (S := S) (K := K) (L := L) x
      refine ⟨r, hr, ?_⟩
      change r • x ∈ C
      rw [hs]
      exact (FractionalIdeal.one_le_dual_one R K) ((FractionalIdeal.mem_one_iff S⁰).mpr ⟨s, rfl⟩)
    have hmem := mem_span_of_local_denominators (K := K) (L := L) P Y x h₀ (fun p hp => hlocal x hx p hp)
    have hle : Submodule.span A (Y : Set L) ≤ (Submodule.span B (C : Set L)).restrictScalars A :=
      Submodule.span_le.mpr (fun y hy => Submodule.subset_span hy)
    exact hle hmem
  have hdual : FractionalIdeal.extendedHom L B C = D := by
    apply FractionalIdeal.coeToSubmodule_injective
    change ((FractionalIdeal.extendedHom L B C : FractionalIdeal B⁰ L) : Submodule B L) = (D : Submodule B L)
    rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.coe_extended_eq_span]
    have hmap (h : S⁰ ≤ Submonoid.comap (algebraMap S B) B⁰) :
        IsLocalization.map (S := L) L (algebraMap S B) h = RingHom.id L := by
      apply IsLocalization.ringHom_ext S⁰
      ext s
      simp only [RingHom.comp_apply, IsLocalization.map_eq, RingHom.id_apply, ← IsScalarTower.algebraMap_apply]
    rw [hmap, RingHom.coe_id, Set.image_id]
    exact hspanCD
  apply (FractionalIdeal.coeIdeal_inj (K := L)).mp
  rw [← FractionalIdeal.extendedHom_coeIdeal_eq_map (K := L),
    coeIdeal_differentIdeal A K L B, coeIdeal_differentIdeal R K L S]
  change D⁻¹ = FractionalIdeal.extendedHom L B C⁻¹
  rw [map_inv₀, hdual]

end NumberFieldText.Ch17
