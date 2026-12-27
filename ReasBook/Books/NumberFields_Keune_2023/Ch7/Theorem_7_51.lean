/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import NumberFields_Keune_2023.Ch7.Remark_7_50
public import NumberFields_Keune_2023.Ch7.Proposition_7_43
public import NumberFields_Keune_2023.Ch7.Theorem_7_46
public import NumberFields_Keune_2023.Ch1.Proposition_1_78
public import NumberFields_Keune_2023.Ch1.Corollary_1_84
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.Perfect

/-! # Theorem 7.30 · Keune, *Number Fields* -/

@[expose] public section

open scoped Pointwise
open UniqueFactorizationMonoid

namespace NumberFieldText.Ch7
attribute [local instance] Ideal.Quotient.field

private theorem relativeBasis_discriminant_span
    {R K L ι : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L)
    (hb : NumberField.IsRelativeIntegralBasis R b) (d : R)
    (hd : algebraMap R K d = Algebra.discr K b) :
    Ideal.discriminant R K L = Ideal.span {d} := by
  letI : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R K L _
  obtain ⟨a,ha⟩ := hb.exists_basis
  exact (Ideal.discriminant_eq_span_iff a b ha d hd).2 a.span_eq

universe u v w

open scoped Classical in
private theorem discr_compositum_pid
    {R : Type u} {K : Type v} {L : Type w} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (F₁ F₂ : IntermediateField K L)
    (hcomp : F₁ ⊔ F₂ = ⊤)
    (hdegree : Module.finrank K L = Module.finrank K F₁ * Module.finrank K F₂)
    (hunram : Ideal.discriminant R K F₂ = ⊤) :
    Ideal.discriminant R K L =
      (Ideal.discriminant R K F₁) ^ Module.finrank K F₂ := by
  classical
  letI : IsScalarTower R F₁ L := IsScalarTower.to₁₃₄ R K F₁ L
  letI : IsScalarTower R F₂ L := IsScalarTower.to₁₃₄ R K F₂ L
  haveI : Module.IsTorsionFree R F₁ := Module.IsTorsionFree.trans_faithfulSMul R K F₁
  haveI : Module.IsTorsionFree R F₂ := Module.IsTorsionFree.trans_faithfulSMul R K F₂
  obtain ⟨ι,b₁,hb₁⟩ := NumberField.exists_basis_span_eq_integralClosure.{u,v,w,0} (R := R) (K := K) (L := F₁)
  obtain ⟨κ,b₂,hb₂⟩ := NumberField.exists_basis_span_eq_integralClosure.{u,v,w,0} (R := R) (K := K) (L := F₂)
  haveI : Finite ι := Module.Finite.finite_basis b₁
  haveI : Finite κ := Module.Finite.finite_basis b₂
  letI : Fintype ι := Fintype.ofFinite _
  letI : Fintype κ := Fintype.ofFinite _
  obtain ⟨d₁,hd₁⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.discr_isIntegral (K := K) (fun i ↦ hb₁.isIntegral_apply i))
  obtain ⟨d₂,hd₂⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.discr_isIntegral (K := K) (fun i ↦ hb₂.isIntegral_apply i))
  have hD₁ := relativeBasis_discriminant_span b₁ hb₁ d₁ hd₁
  have hD₂ := relativeBasis_discriminant_span b₂ hb₂ d₂ hd₂
  have hLD : F₁.LinearDisjoint F₂ := by
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    rwa [hcomp, IntermediateField.finrank_top']
  have hcomp' : F₁.toSubalgebra ⊔ F₂.toSubalgebra = ⊤ := by
    simpa [IntermediateField.sup_toSubalgebra_of_isAlgebraic_right] using
      congrArg IntermediateField.toSubalgebra hcomp
  let C := hLD.basisOfBasisRight hcomp' b₂
  let e := b₁.smulTower C
  have he (i : ι × κ) : e i = algebraMap F₁ L (b₁ i.1) * algebraMap F₂ L (b₂ i.2) := by
    simp [e,C,Module.Basis.smulTower_apply, hLD.basisOfBasisRight_apply,Algebra.smul_def]
  have hint (i : ι × κ) : IsIntegral R (e i) := by
    rw [he]
    exact ((hb₁.isIntegral_apply i.1).algebraMap).mul ((hb₂.isIntegral_apply i.2).algebraMap)
  have hspan₁ : ((integralClosure R F₁).map (IsScalarTower.toAlgHom R F₁.toSubalgebra L)).toSubmodule =
      Submodule.span R (Set.range (fun i ↦ algebraMap F₁ L (b₁ i))) := by
    change Submodule.map (IsScalarTower.toAlgHom R F₁ L).toLinearMap (integralClosure R F₁).toSubmodule = _
    rw [← show Submodule.span R (Set.range b₁) = _ from hb₁, Submodule.map_span, ← Set.range_comp]
    rfl
  have hspan₂ : ((integralClosure R F₂).map (IsScalarTower.toAlgHom R F₂.toSubalgebra L)).toSubmodule =
      Submodule.span R (Set.range (fun i ↦ algebraMap F₂ L (b₂ i))) := by
    change Submodule.map (IsScalarTower.toAlgHom R F₂ L).toLinearMap (integralClosure R F₂).toSubmodule = _
    rw [← show Submodule.span R (Set.range b₂) = _ from hb₂, Submodule.map_span, ← Set.range_comp]
    rfl
  have hprod : Submodule.span R (Set.range e) =
      ((integralClosure R F₁).map (IsScalarTower.toAlgHom R F₁.toSubalgebra L)).toSubmodule *
      ((integralClosure R F₂).map (IsScalarTower.toAlgHom R F₂.toSubalgebra L)).toSubmodule := by
    rw [hspan₁,hspan₂,Submodule.span_mul_span]
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      rw [he]
      exact Set.mul_mem_mul (Set.mem_range_self i.1) (Set.mem_range_self i.2)
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨(i,j),he _⟩
  have hbe : NumberField.IsRelativeIntegralBasis R e := by
    change Submodule.span R (Set.range e) = (integralClosure R L).toSubmodule
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hint i
    · have h := Ideal.discriminant_add_smul_le_mul (R := R) F₁ F₂ hcomp hdegree
      rw [hunram, Ideal.add_eq_sup, sup_top_eq, Submodule.top_smul] at h
      rwa [hprod]
  have hm : Algebra.traceMatrix F₁ C =
      (Algebra.traceMatrix K b₂).map (algebraMap K F₁) := by
    ext i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, C,
      hLD.basisOfBasisRight_apply, Matrix.map_apply, ← map_mul, hLD.trace_algebraMap hcomp]
  have hdC : Algebra.discr F₁ C = algebraMap K F₁ (Algebra.discr K b₂) := by
    rw [Algebra.discr_def, hm]
    change ((algebraMap K F₁).mapMatrix _).det = _
    rw [← RingHom.map_det, ← Algebra.discr_def]
  have hd : algebraMap R K (d₁ ^ Module.finrank K F₂ * d₂ ^ Module.finrank K F₁) =
      Algebra.discr K e := by
    rw [Algebra.discr_smulTower_basis, hdC, Algebra.norm_algebraMap, map_mul, map_pow, map_pow,
      hd₁,hd₂,Module.finrank_eq_card_basis b₂]
  rw [relativeBasis_discriminant_span e hbe _ hd, ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ← hD₁, ← hD₂, hunram,
    Ideal.top_pow, Ideal.mul_top]

private theorem prime_pow_eq_imp {A : Type*} [CommRing A] [IsDedekindDomain A]
    (P : Ideal A) (hp : Irreducible P) {m n : ℕ} (h : P ^ m = P ^ n) : m = n := by
  have hh := congrArg (fun I : Ideal A ↦ (normalizedFactors I).card) h
  simpa only [hp.normalizedFactors_pow, Multiset.card_replicate] using hh

theorem discr_prime_exponent_of_compositum
    {R K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (F₁ F₂ : IntermediateField K L)
    [Algebra R F₁] [IsScalarTower R K F₁] [IsScalarTower R F₁ L]
    [Algebra R F₂] [IsScalarTower R K F₂] [IsScalarTower R F₂ L]
    (hcomp : F₁ ⊔ F₂ = ⊤)
    (hdegree : Module.finrank K L = Module.finrank K F₁ * Module.finrank K F₂)
    (p : Ideal R) [p.IsMaximal] [PerfectField (R ⧸ p)] (hp : p ≠ ⊥)
    (hram : p ∣ Ideal.discriminant R K F₁)
    (hunram : ¬ p ∣ Ideal.discriminant R K F₂) :
    (normalizedFactors (Ideal.discriminant R K L)).count p =
      Module.finrank K F₂ * (normalizedFactors (Ideal.discriminant R K F₁)).count p  := by
  classical
  let A := Localization.AtPrime p
  let f : A →+* K := IsLocalization.lift (M := p.primeCompl) (g := algebraMap R K)
    (fun x ↦ isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr (by
      intro h
      exact x.2 (h ▸ p.zero_mem))))
  letI : Algebra A K := f.toAlgebra
  haveI : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq (fun x ↦ by
    change algebraMap R K x = f (algebraMap R A x)
    simp [f])
  haveI : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    p.primeCompl A K
  letI : Algebra A L := ((algebraMap K L).comp f).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R A L := IsScalarTower.to₁₂₄ R A K L
  haveI : IsDiscreteValuationRing A := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp A
  haveI : IsScalarTower R A F₁ := IsScalarTower.to₁₂₄ R A K F₁
  haveI : IsScalarTower R A F₂ := IsScalarTower.to₁₂₄ R A K F₂
  have hloc := Ideal.discriminant_localization (R := R) (Rₘ := A) (K := K) (L := L) p.primeCompl
  have hloc₁ := Ideal.discriminant_localization (R := R) (Rₘ := A) (K := K) (L := F₁) p.primeCompl
  have hloc₂ := Ideal.discriminant_localization (R := R) (Rₘ := A) (K := K) (L := F₂) p.primeCompl
  have hunram' : Ideal.discriminant A K F₂ = ⊤ := by
    rw [← hloc₂]
    exact IsLocalization.AtPrime.map_eq_top_of_not_le (S := A) (fun h ↦ hunram (Ideal.dvd_iff_le.mpr h))
  have hlocal := discr_compositum_pid (R := A) F₁ F₂ hcomp hdegree hunram'
  rw [← hloc, ← hloc₁] at hlocal
  have hmap (I : Ideal R) (hI : I ≠ ⊥) :
      Ideal.map (algebraMap R A) I =
        (Ideal.map (algebraMap R A) p) ^ (normalizedFactors I).count p := by
    obtain ⟨Q,hQ,hfac⟩ := Ideal.eq_prime_pow_mul_coprime hI p
    have hQ' : ¬ Q ≤ p := by
      intro h
      have he : p = ⊤ := (sup_eq_left.mpr h).symm.trans hQ
      exact Ideal.IsPrime.ne_top' he
    conv_lhs => rw [hfac]
    rw [Ideal.map_mul, Ideal.map_pow, IsLocalization.AtPrime.map_eq_top_of_not_le (S := A) hQ', Ideal.mul_top]
  rw [hmap _ (Ideal.discriminant_ne_bot R K L),
    hmap _ (Ideal.discriminant_ne_bot R K F₁), ← pow_mul, mul_comm] at hlocal
  let P := Ideal.map (algebraMap R A) p
  have hP0 : P ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective
    (IsLocalization.injective A p.primeCompl_le_nonZeroDivisors)).not.mpr hp
  have hPprime : P.IsPrime := by
    change (Ideal.map (algebraMap R A) p).IsPrime
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal p A]
    infer_instance
  have hPir := (Ideal.prime_of_isPrime hP0 hPprime).irreducible
  change P ^ (normalizedFactors (Ideal.discriminant R K L)).count p =
    P ^ (Module.finrank K F₂ * (normalizedFactors (Ideal.discriminant R K F₁)).count p) at hlocal
  exact prime_pow_eq_imp P hPir hlocal

end NumberFieldText.Ch7
