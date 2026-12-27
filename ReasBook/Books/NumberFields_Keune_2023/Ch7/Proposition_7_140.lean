/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Proposition_7_140_Galois
public import NumberFields_Keune_2023.Ch7.Proposition_7_140_RelNorm
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! # Proposition 7.69 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped nonZeroDivisors Pointwise

namespace FractionalIdeal

universe u v w x

variable {R : Type u} [CommRing R] [IsDedekindDomain R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]
variable {L : Type w} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable {S : Type x} [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
  [Module.IsTorsionFree R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [IsFractionRing S L]

set_option maxHeartbeats 1000000 in

theorem relNormOfIsIntegralClosure_extendedHom_eq_pow (𝔞 : FractionalIdeal R⁰ K) :
    relNormOfIsIntegralClosure R (extendedHom L S 𝔞) = 𝔞 ^ Module.finrank K L := by
  let f : FractionalIdeal R⁰ K →*₀ FractionalIdeal R⁰ K :=
    (relNormOfIsIntegralClosure R).comp (extendedHom L S).toMonoidWithZeroHom
  have hcoe (I : Ideal R) : f (I : FractionalIdeal R⁰ K) =
      (I : FractionalIdeal R⁰ K) ^ Module.finrank K L := by
    change relNormOfIsIntegralClosure R (extendedHom L S (I : FractionalIdeal R⁰ K)) = _
    rw [extendedHom_coeIdeal_eq_map, relNormOfIsIntegralClosure_coeIdeal,
      Ideal.relNorm_algebraMap, coeIdeal_pow]
    letI := FractionRing.liftAlgebra R (FractionRing S)
    rw [Algebra.IsAlgebraic.finrank_of_isFractionRing R (FractionRing R) S (FractionRing S),
      ← Algebra.IsAlgebraic.finrank_of_isFractionRing R K S L]
  have hd : (Ideal.span {(𝔞.den : R)} : FractionalIdeal R⁰ K) * 𝔞 = 𝔞.num := by
    rw [coeIdeal_span_singleton]
    exact 𝔞.den_mul_self_eq_num'
  have hh := congrArg f hd
  rw [map_mul, hcoe, hcoe] at hh
  rw [← hd, mul_pow] at hh
  have hne : (Ideal.span {(𝔞.den : R)} : FractionalIdeal R⁰ K) ≠ 0 :=
    coeIdeal_ne_zero.2 (by simpa using nonZeroDivisors.coe_ne_zero 𝔞.den)
  exact mul_left_cancel₀ (pow_ne_zero _ hne) hh

set_option maxHeartbeats 1000000 in
private theorem ideal_map_relNorm_eq_prod [FiniteDimensional K L] [IsGalois K L]
    (J : Ideal S) :
    (Ideal.relNorm R J).map (algebraMap R S) =
      ∏ σ : Gal(L/K), J.map (galRestrict R K L S σ : S →+* S) := by
  classical
  let G := Gal(L/K)
  letI : MulSemiringAction G S := IsIntegralClosure.MulSemiringAction R K L S
  haveI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  haveI : IsGaloisGroup G R S := IsGaloisGroup.of_isFractionRing G R S K L
  letI := FractionRing.liftAlgebra R (FractionRing S)
  letI := IsFractionRing.mulSemiringAction G S (FractionRing S)
  haveI : IsGalois (FractionRing R) (FractionRing S) :=
    IsGaloisGroup.isGalois G _ _
  change (Ideal.relNorm R J).map (algebraMap R S) = ∏ σ : G, σ • J
  by_cases hJ : J = ⊥
  · simp [hJ, Ideal.relNorm_bot, Finset.prod_const]
  rw [← Ideal.prod_normalizedFactors_eq_self hJ]
  refine Multiset.prod_induction (fun I : Ideal S =>
    (Ideal.relNorm R I).map (algebraMap R S) = ∏ σ : G, σ • I) _ ?_ ?_ ?_
  · intro I₁ I₂ h₁ h₂
    rw [map_mul, Ideal.map_mul, h₁, h₂]
    simp only [smul_mul', Finset.prod_mul_distrib]
  · rw [map_one, Ideal.one_eq_top, Ideal.map_top]
    rw [← Ideal.one_eq_top]
    simp only [smul_one, Finset.prod_const_one]
  · intro P hP
    have hP0 : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
    rw [Ideal.mem_normalizedFactors_iff hJ] at hP
    haveI : P.IsPrime := hP.1
    haveI : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP.1
    let p := P.under R
    haveI : p.IsMaximal := inferInstance
    haveI : P.LiesOver p := inferInstance
    have hp0 : p ≠ ⊥ := Ideal.under_ne_bot R hP0
    let T : Finset (Ideal S) := (p.primesOver S).toFinset
    let n := (Finset.univ.filter (fun σ : G => σ • P = P)).card
    have hm (σ : G) (_ : σ ∈ Finset.univ) : σ • P ∈ T := by
      change σ • P ∈ (p.primesOver S).toFinset
      rw [Set.mem_toFinset]
      exact ⟨inferInstance, inferInstance⟩
    have hc (Q : Ideal S) (hQ : Q ∈ T) :
        (Finset.univ.filter (fun σ : G => σ • P = Q)).card = n := by
      have hh : Q ∈ p.primesOver S := Set.mem_toFinset.mp hQ
      haveI : Q.IsPrime := hh.1
      haveI : Q.LiesOver p := hh.2
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P Q G
      subst Q
      unfold n
      apply Finset.card_bij' (fun σ _ => g⁻¹ * σ) (fun τ _ => g * τ)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [mul_smul, hσ, inv_smul_smul]
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [mul_smul, hσ]
      · intro σ _
        simp
      · intro σ _
        simp
    have hcard : T.card * n = Nat.card G := by
      rw [Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_card_fiberwise hm]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G
    rw [Set.ncard_eq_toFinset_card'] at hfund
    have hT : T.card ≠ 0 := by
      exact Finset.card_ne_zero.mpr ⟨P, Set.mem_toFinset.mpr ⟨inferInstance, inferInstance⟩⟩
    have hn : n = p.ramificationIdxIn S * p.inertiaDegIn S :=
      (mul_right_inj' hT).mp (hcard.trans hfund.symm)
    rw [Ideal.relNorm_eq_pow_of_isPrime_isGalois P p, Ideal.map_pow,
      Ideal.map_algebraMap_eq_finsetProd_pow hp0, ← Finset.prod_pow]
    have hprod := Finset.prod_fiberwise_of_maps_to' hm (id : Ideal S → Ideal S)
    simp only [id_eq] at hprod
    rw [← hprod]
    apply Finset.prod_congr rfl
    intro Q hQ
    have hh : Q ∈ p.primesOver S := Set.mem_toFinset.mp hQ
    haveI : Q.IsPrime := hh.1
    haveI : Q.LiesOver p := hh.2
    simp only [Finset.prod_const, hc Q hQ, hn, ← pow_mul]
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q G,
      Ideal.inertiaDegIn_eq_inertiaDeg p P G]

set_option maxHeartbeats 4000000 in

theorem extendedHom_relNormOfIsIntegralClosure_eq_prod [FiniteDimensional K L] [IsGalois K L]
    (𝔟 : FractionalIdeal S⁰ L) :
    extendedHom L S (relNormOfIsIntegralClosure R 𝔟 : FractionalIdeal R⁰ K) =
      ∏ σ : Gal(L/K), galoisConj R σ 𝔟 := by
  classical
  let f : FractionalIdeal S⁰ L →*₀ FractionalIdeal S⁰ L :=
    (extendedHom L S).toMonoidWithZeroHom.comp (relNormOfIsIntegralClosure R :
      FractionalIdeal S⁰ L →*₀ FractionalIdeal R⁰ K)
  have hc (J : Ideal S) : f (J : FractionalIdeal S⁰ L) =
      ∏ σ : Gal(L/K), galoisConj R σ (J : FractionalIdeal S⁰ L) := by
    change extendedHom L S (relNormOfIsIntegralClosure R (J : FractionalIdeal S⁰ L) :
      FractionalIdeal R⁰ K) = _
    rw [relNormOfIsIntegralClosure_coeIdeal, extendedHom_coeIdeal_eq_map,
      ideal_map_relNorm_eq_prod (R := R) (K := K) (L := L)]
    simp only [galoisConj_coeIdeal]
    exact map_prod (coeIdealHom S⁰ L) _ _
  have hd : (Ideal.span {(𝔟.den : S)} : FractionalIdeal S⁰ L) * 𝔟 = 𝔟.num := by
    rw [coeIdeal_span_singleton]
    exact 𝔟.den_mul_self_eq_num'
  have h₁ := congrArg f hd
  rw [map_mul, hc, hc] at h₁
  have h₂ := congrArg (fun I : FractionalIdeal S⁰ L =>
    ∏ σ : Gal(L/K), galoisConj R σ I) hd
  simp only [galoisConj, map_mul, Finset.prod_mul_distrib] at h₂
  have he : (∏ σ : Gal(L/K),
      galoisConj R σ (Ideal.span {(𝔟.den : S)} : FractionalIdeal S⁰ L)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro σ _
    have hnon : (Ideal.span {(𝔟.den : S)} : FractionalIdeal S⁰ L) ≠ 0 :=
      coeIdeal_ne_zero.2 (by simpa using nonZeroDivisors.coe_ne_zero 𝔟.den)
    rw [galoisConj]
    let e : FractionalIdeal S⁰ L ≃+* FractionalIdeal S⁰ L :=
      ringEquivOfRingEquiv L L (galRestrict R K L S σ)
    exact e.map_ne_zero_iff.mpr hnon
  exact mul_left_cancel₀ he (h₁.trans h₂.symm)

end FractionalIdeal
