/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import NumberFields_Keune_2023.Ch7.Proposition_7_43
public import NumberFields_Keune_2023.Ch7.Theorem_7_46
public import NumberFields_Keune_2023.Ch1.Proposition_1_78
public import Mathlib.RingTheory.Localization.NormTrace
public import Mathlib.RingTheory.DedekindDomain.Instances
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Theorem 17.28 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped nonZeroDivisors
open Module IsLocalization IsScalarTower IsFractionRing Algebra
attribute [local instance] FractionRing.liftAlgebra
attribute [local instance] Localization.AtPrime.algebra_localization_localization

namespace Ideal

private theorem discr_eq_span_free
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra R K] [Algebra S L] [Algebra R S] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
    [IsFractionRing R K] [IsFractionRing S L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsIntegralClosure S R L] [Module.Finite R S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R S) :
    discriminant R K L = span {Algebra.discr R b} := by
  letI := IsIntegralClosure.isLocalization R K L S
  let c := b.localizationLocalization K R⁰ L
  exact (discriminant_eq_span_iff b c (fun i => (Basis.localizationLocalization_apply K R⁰ L b i).symm)
    (Algebra.discr R b) (Algebra.discr_localizationLocalization R R⁰ L b).symm).mpr b.span_eq

private theorem isScalarTower_of_localization
    {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R B C]
    (U : Submonoid R) [IsLocalization U A] : IsScalarTower A B C := by
  apply IsScalarTower.of_algebraMap_eq'
  apply IsLocalization.ringHom_ext U
  ext r
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [← IsScalarTower.algebraMap_apply R A C, ← IsScalarTower.algebraMap_apply R A B,
    ← IsScalarTower.algebraMap_apply R B C]

universe u v w x y

variable {R : Type u} {K : Type v} {L : Type w} {M : Type x} {S : Type y}
variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
variable [Algebra.IsSeparable K L]
variable [Field M] [Algebra L M] [Algebra K M] [Algebra R M] [IsScalarTower K L M]
variable [IsScalarTower R K M] [FiniteDimensional K M] [FiniteDimensional L M]
variable [Algebra.IsSeparable L M]
variable [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
variable [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
variable [Algebra S M] [IsScalarTower S L M] [Module.Finite R S] [Module.IsTorsionFree R S]

set_option maxHeartbeats 1000000 in
-- The localized integral closure and scalar tower instance elaboration requires additional heartbeats.

theorem discriminant_tower :
    discriminant R K M =
      (discriminant R K L) ^ Module.finrank L M * relNorm R (discriminant S L M) := by
  classical
  letI : IsScalarTower R S M := IsScalarTower.of_algebraMap_eq fun a => by
    calc
      algebraMap R M a = algebraMap K M (algebraMap R K a) := IsScalarTower.algebraMap_apply R K M a
      _ = algebraMap L M (algebraMap K L (algebraMap R K a)) := IsScalarTower.algebraMap_apply K L M _
      _ = algebraMap L M (algebraMap R L a) := by rw [IsScalarTower.algebraMap_apply R K L a]
      _ = algebraMap S M (algebraMap R S a) := by rw [IsScalarTower.algebraMap_apply R S L, ← IsScalarTower.algebraMap_apply S L M]
  letI : Algebra.IsSeparable K M := Algebra.IsSeparable.trans K L M
  let T : Type x := ↥(integralClosure S M)
  letI : IsDedekindDomain T := IsIntegralClosure.isDedekindDomain S L M T
  letI : IsFractionRing T M := IsIntegralClosure.isFractionRing_of_finite_extension S L M T
  letI : Algebra R T := (algebraMap S T).comp (algebraMap R S) |>.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T M := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply R S T, ← IsScalarTower.algebraMap_apply S T M, ← IsScalarTower.algebraMap_apply R S M]
  letI : Module.Finite S T := IsIntegralClosure.finite S L M T
  letI : Module.Finite R T := Module.Finite.trans S T
  letI : Module.IsTorsionFree S T := by
    haveI : Module.IsTorsionFree S M := Module.IsTorsionFree.trans_faithfulSMul S L M
    exact Module.IsTorsionFree.of_faithfulSMul T S M
  letI : Module.IsTorsionFree R T := Module.IsTorsionFree.trans_faithfulSMul R S T
  letI : IsIntegralClosure T R M := IsIntegralClosure.of_isIntegrallyClosedIn
  refine Ideal.eq_of_localization_maximal fun P hP => ?_
  by_cases hP0 : P = ⊥
  · have htop (I : Ideal R) (hne : I ≠ ⊥) : I = ⊤ := by
      by_contra hne'
      exact hne ((hP.eq_of_le hne' (hP0.symm ▸ bot_le)).symm.trans hP0)
    rw [htop _ (discriminant_ne_bot R K M), htop _ (discriminant_ne_bot R K L),
      htop _ (relNorm_eq_bot_iff.not.mpr (discriminant_ne_bot S L M))]
    simp [← Ideal.one_eq_top]
  letI : NeZero P := ⟨hP0⟩
  let A := Localization.AtPrime P
  let B := Localization (Algebra.algebraMapSubmonoid S P.primeCompl)
  let C := Localization (Algebra.algebraMapSubmonoid T P.primeCompl)
  letI : Algebra A B := inferInstance
  letI : Algebra B C := Localization.AtPrime.algebra_localization_localization S T (P := P)
  letI : Algebra A C := inferInstance
  have hA : P.primeCompl ≤ R⁰ := P.primeCompl_le_nonZeroDivisors
  have hB : Algebra.algebraMapSubmonoid S P.primeCompl ≤ S⁰ :=
    algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul S hA
  have hC : Algebra.algebraMapSubmonoid T P.primeCompl ≤ T⁰ :=
    algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul T hA
  letI : Algebra A K := IsLocalization.localizationAlgebraOfSubmonoidLe A K P.primeCompl R⁰ hA
  letI : Algebra B L := IsLocalization.localizationAlgebraOfSubmonoidLe B L _ S⁰ hB
  letI : Algebra C M := IsLocalization.localizationAlgebraOfSubmonoidLe C M _ T⁰ hC
  letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  letI : Algebra A M := ((algebraMap K M).comp (algebraMap A K)).toAlgebra
  letI : Algebra B M := ((algebraMap L M).comp (algebraMap B L)).toAlgebra
  letI : IsScalarTower R A K := IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ hA
  letI : IsScalarTower S B L := IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ hB
  letI : IsScalarTower T C M := IsScalarTower.of_algebraMap_eq (R := T) (S := C) (A := M)
    (fun t => by
      simp [RingHom.algebraMap_toAlgebra])
  letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A K M := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower B L M := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R A L := IsScalarTower.to₁₂₄ R A K L
  letI : IsScalarTower R A M := IsScalarTower.to₁₂₄ R A K M
  letI : IsScalarTower S B M := IsScalarTower.to₁₂₄ S B L M
  letI : IsScalarTower R B L := IsScalarTower.to₁₃₄ R S B L
  letI : IsScalarTower R C M := IsScalarTower.to₁₃₄ R T C M
  letI : IsScalarTower S C M := IsScalarTower.to₁₃₄ S T C M
  letI : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl A K
  letI : IsFractionRing B L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Algebra.algebraMapSubmonoid S P.primeCompl) B L
  letI : IsFractionRing C M := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Algebra.algebraMapSubmonoid T P.primeCompl) C M
  letI : IsScalarTower A B L := isScalarTower_of_localization P.primeCompl
  letI : IsScalarTower A C M := isScalarTower_of_localization P.primeCompl
  letI : IsScalarTower B C M := isScalarTower_of_localization (Algebra.algebraMapSubmonoid S P.primeCompl)
  letI : IsIntegralClosure B A L := IsIntegralClosure.of_isIntegrallyClosedIn
  letI : IsIntegralClosure C A M := IsIntegralClosure.of_isIntegrallyClosedIn
  letI : IsIntegralClosure C B M := IsIntegralClosure.of_isIntegrallyClosedIn
  letI : Module.Free A B := inferInstance
  letI : Module.Free B C := inferInstance
  let b := Module.Free.chooseBasis A B
  let c := Module.Free.chooseBasis B C
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex A B)
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex B C)
  have hloc : (discriminant S L M).map (algebraMap S B) = discriminant B L M :=
    discriminant_localization (Algebra.algebraMapSubmonoid S P.primeCompl)
  have hloc₁ : (discriminant R K L).map (algebraMap R A) = discriminant A K L :=
    discriminant_localization P.primeCompl
  have hloc₂ : (discriminant R K M).map (algebraMap R A) = discriminant A K M :=
    discriminant_localization P.primeCompl
  have hnorm : (relNorm R (discriminant S L M)).map (algebraMap R A) =
      relNorm A (discriminant B L M) := by
    rw [← hloc,← spanNorm_eq R,← spanNorm_eq A]
    exact (spanIntNorm_localization R (discriminant S L M) P.primeCompl hA B).symm
  rw [Ideal.map_mul,Ideal.map_pow,hloc₁,hloc₂,hnorm,
    discr_eq_span_free (K := K) (L := M) (b.smulTower c),discr_eq_span_free (K := K) (L := L) b,discr_eq_span_free (K := L) (L := M) c,
    relNorm_singleton,Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, Algebra.intNorm_eq_norm,
    Algebra.discr_smulTower_of_finite_bases b c]
  letI := IsIntegralClosure.isLocalization B L M C
  have hc := Module.finrank_eq_card_basis (c.localizationLocalization L B⁰ M)
  rw [hc]

end Ideal
