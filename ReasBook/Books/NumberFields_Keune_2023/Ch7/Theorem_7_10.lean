/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Remark_7_6
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Valuation.Integral

/-! # Theorem 7.7 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch7
open IsDedekindDomain

private theorem mem_localizationAt_exact {A F : Type*} [CommRing A] [IsDedekindDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] (Q : Set (HeightOneSpectrum A)) (y : F) :
    y ∈ localizationAt Q F ↔ ∀ q ∈ Q, q.valuation F y ≤ 1 := by
  change (∀ q, q ∉ Qᶜ → q.valuation F y ≤ 1) ↔ _
  simp

variable {R S K L : Type*} [CommRing R] [ded : IsDedekindDomain R]
  [Field K] [Algebra R K] [frac : IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [towerK : IsScalarTower R K L]
  [finiteKL : FiniteDimensional K L] [sepKL : Algebra.IsSeparable K L]
  [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L] [towerS : IsScalarTower R S L]
  [integralS : IsIntegralClosure S R L] [IsFractionRing S L]
include ded frac towerK finiteKL sepKL towerS integralS

open IsDedekindDomain
open scoped nonZeroDivisors

private theorem map_base_mem_above (P : Set (HeightOneSpectrum R)) (b : K)
    (hb : b ∈ localizationAt P K) :
    algebraMap K L b ∈ localizationAt (aboveHeightOne (S := S) P) L := by
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 <| by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 <| by
    intro a b hab
    apply FaithfulSMul.algebraMap_injective R L
    simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap S L) hab
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  apply (mem_localizationAt_exact (aboveHeightOne (S := S) P) (algebraMap K L b)).2
  intro q hq
  obtain ⟨p,hp,hlo⟩ := hq
  letI := hlo
  rw [← HeightOneSpectrum.valuation_liesOver L p q]
  exact pow_le_one₀ zero_le ((mem_localizationAt_exact P b).1 hb p hp)

/-- The intersection of the valuation rings at the primes above `P` is generated
by the images of the base intersection `R_P` and the integral closure `S`. -/
theorem above_family_eq_baseLocalization_mul (P : Set (HeightOneSpectrum R)) :
    (localizationAt (aboveHeightOne (S := S) P) L).restrictScalars R =
      Algebra.adjoin R ((algebraMap S L).range ∪
        (IsScalarTower.toAlgHom R K L) '' (localizationAt P K : Set K)) := by

  classical
  haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 <| by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 <| by
    intro a b hab
    apply FaithfulSMul.algebraMap_injective R L
    simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap S L) hab
  let A := Algebra.adjoin R ((algebraMap S L).range ∪
        (IsScalarTower.toAlgHom R K L) '' (localizationAt P K : Set K))
  apply le_antisymm
  · intro x hx
    change x ∈ localizationAt (aboveHeightOne (S := S) P) L at hx
    change x ∈ A
    -- The denominator ideal in S and its contraction to R.
    let J : Ideal S := {
      carrier := {s | ∃ y : S, algebraMap S L y = algebraMap S L s * x}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro a b ⟨y,hy⟩ ⟨z,hz⟩
        exact ⟨y+z,by rw [map_add,hy,hz,map_add,add_mul]⟩
      smul_mem' := by
        rintro a b ⟨y,hy⟩
        exact ⟨a*y,by rw [smul_eq_mul,map_mul,map_mul,hy,mul_assoc]⟩ }
    let I : Ideal R := J.comap (algebraMap R S)
    have hI0 : I ≠ ⊥ := by
      obtain ⟨a,ha⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors R) x
        (Algebra.IsIntegral.isIntegral (R := K) x)
      obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).1 ha
      have hm : (a : R) ∈ I := by
        change ∃ y:S, algebraMap S L y = algebraMap S L (algebraMap R S a) * x
        refine ⟨y,?_⟩
        change algebraMap S L y = (a : R) • x at hy
        simpa only [← IsScalarTower.algebraMap_apply,Algebra.smul_def] using hy
      intro he
      have hz : (a : R) = 0 := by simpa [he] using hm
      exact (mem_nonZeroDivisors_iff_ne_zero.mp a.property) hz
    have havoid (p : HeightOneSpectrum R) (hp : p ∈ P) : ¬ I ≤ p.asIdeal := by
      intro hle
      obtain ⟨q,hJq,hqprime,hqcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
        p.asIdeal J hle
      letI : q.IsPrime := hqprime
      haveI : q.LiesOver p.asIdeal := ⟨hqcomap.symm⟩
      have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q
      let w : HeightOneSpectrum S := ⟨q,hqprime,hq0⟩
      have hw : w ∈ aboveHeightOne (S := S) P := ⟨p,hp,inferInstance⟩
      obtain ⟨a,b,hab⟩ := w.exists_primeCompl_mul_eq_of_integer x
        ((mem_localizationAt_exact _ _).1 hx w hw)
      have hbJ : (b : S) ∈ J := ⟨a,by simpa [mul_comm] using hab.symm⟩
      exact b.property (hJq hbJ)
    let If : FractionalIdeal R⁰ K := I
    have hIf : If ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI0
    have hinv (b : K) (hb : b ∈ If⁻¹) : b ∈ localizationAt P K := by
      apply (mem_localizationAt_exact P b).2
      intro p hp
      have hI := havoid p hp
      obtain ⟨a,ha,han⟩ := Set.not_subset.mp hI
      have hprod : b * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
        (FractionalIdeal.mem_inv_iff hIf).1 hb _ (FractionalIdeal.mem_coeIdeal_of_mem _ ha)
      obtain ⟨c,hc⟩ := (FractionalIdeal.mem_one_iff _).1 hprod
      have he := congrArg (p.valuation K) hc
      rw [map_mul, p.valuation_of_algebraMap (K := K) a,
        (p.intValuation_eq_one_iff_mem_primeCompl a).2 han,mul_one] at he
      rw [← he]
      exact p.valuation_le_one c
    have h1 : (1:K) ∈ If * If⁻¹ := by
      rw [mul_inv_cancel₀ hIf]
      exact FractionalIdeal.one_mem_one _
    have hx' : algebraMap K L (1:K)*x ∈ A := by
      refine FractionalIdeal.mul_induction_on h1 ?_ ?_
      · intro a ha b hb
        obtain ⟨r,hr,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
        obtain ⟨y,hy⟩ := (show ∃ y:S, algebraMap S L y =
          algebraMap S L (algebraMap R S r)*x from hr)
        have hyA : algebraMap S L y ∈ A := Algebra.subset_adjoin (Or.inl ⟨y,rfl⟩)
        have hbA : algebraMap K L b ∈ A := Algebra.subset_adjoin (Or.inr ⟨b,hinv b hb,rfl⟩)
        convert A.mul_mem hyA hbA using 1
        rw [map_mul,hy,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
        ring
      · intro a b ha hb
        rw [map_add,add_mul]
        exact A.add_mem ha hb
    simpa using hx'
  · apply Algebra.adjoin_le
    rintro x (⟨s,rfl⟩ | ⟨b,hb,rfl⟩)
    · change algebraMap S L s ∈ localizationAt (aboveHeightOne (S := S) P) L
      exact (localizationAt (aboveHeightOne (S := S) P) L).algebraMap_mem s
    · exact map_base_mem_above P b hb

/-- In the same ambient field, belonging to `S_Q` means being integral over `R_P`. -/
theorem above_family_eq_integralClosure_of_baseLocalization (P : Set (HeightOneSpectrum R)) :
    let RP := localizationAt P K
    letI : Algebra RP L := ((IsScalarTower.toAlgHom R K L).comp RP.val).toRingHom.toAlgebra
    ∀ x : L, x ∈ localizationAt (aboveHeightOne (S := S) P) L ↔ IsIntegral RP x := by

  classical
  dsimp only
  let RP := localizationAt P K
  letI : Algebra RP L := ((IsScalarTower.toAlgHom R K L).comp RP.val).toRingHom.toAlgebra
  letI : SMul RP L := (inferInstance : Algebra RP L).toSMul
  haveI : IsScalarTower R RP L := IsScalarTower.of_algebraMap_eq (fun r ↦ by
    change algebraMap R L r = algebraMap K L (algebraMap R K r)
    exact IsScalarTower.algebraMap_apply R K L r)
  intro x
  constructor
  · intro hx
    have h := above_family_eq_baseLocalization_mul (R := R) (K := K) (S := S) (L := L) P
    change x ∈ (localizationAt (aboveHeightOne (S := S) P) L).restrictScalars R at hx
    rw [h] at hx
    have hle : Algebra.adjoin R ((algebraMap S L).range ∪
      (IsScalarTower.toAlgHom R K L) '' (localizationAt P K : Set K)) ≤
      (integralClosure RP L).restrictScalars R := by
      apply Algebra.adjoin_le
      rintro y (⟨s,rfl⟩ | ⟨b,hb,rfl⟩)
      · have hS : IsIntegral R (algebraMap S L s) :=
          (IsIntegralClosure.isIntegral_iff (A := S)).2 ⟨s,rfl⟩
        exact hS.tower_top (A := RP)
      · exact isIntegral_algebraMap (R := RP) (x := ⟨b,hb⟩)
    exact hle hx
  · intro hx
    apply (mem_localizationAt_exact (aboveHeightOne (S := S) P) x).2
    intro q hq
    let V := (q.valuation L).valuationSubring
    have hmem (a : RP) : algebraMap RP L a ∈ V := by
      change q.valuation L (algebraMap K L (a : K)) ≤ 1
      exact (mem_localizationAt_exact (aboveHeightOne (S := S) P) _).1 (map_base_mem_above P (a : K) a.property) q hq
    let φ : RP →+* V := (algebraMap RP L).codRestrict V.toSubring hmem
    letI : Algebra RP V := φ.toAlgebra
    haveI : IsScalarTower RP V L := IsScalarTower.of_algebraMap_eq' rfl
    have hx' : IsIntegral V x := hx.tower_top
    exact (Valuation.valuationSubring.integers (q.valuation L)).isIntegral_iff_v_le_one.1 hx'

end NumberFieldText.Ch7
