/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Definition_7_65
public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-! # Proposition 7.35 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise
open Ideal

namespace Ideal

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}

variable [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S] [SMulDistribClass Gal(L/K) S L]
variable {p : Ideal R} [p.IsMaximal] {q : Ideal S} [q.IsMaximal] [q.LiesOver p]
  [Algebra (integralClosure R (decompositionField q : IntermediateField K L)) S]
  [IsScalarTower R (integralClosure R (decompositionField q : IntermediateField K L)) S]
  [IsScalarTower (integralClosure R (decompositionField q : IntermediateField K L)) S L]

theorem primesOver_under_decompositionField_eq_singleton :
    (q.under (integralClosure R (decompositionField q :
      IntermediateField K L))).primesOver S = {q} := by
  let D : IntermediateField K L := decompositionField q
  let A := integralClosure R D
  letI : IsDomain S := Function.Injective.isDomain (algebraMap S L)
    (IsIntegralClosure.algebraMap_injective S R L)
  letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  letI : IsFractionRing A D := IsIntegralClosure.isFractionRing_of_finite_extension R K D A
  letI : IsDecompositionField K L q D := by
    unfold D Ideal.decompositionField Ideal.decompositionGroup IntermediateField.fixedField
    infer_instance
  letI : IsDedekindDomain A := integralClosure.isDedekindDomain R K D
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  letI : Algebra.IsIntegral A S := Algebra.IsIntegral.tower_top R
  exact IsDecompositionField.primesOver_eq_singleton K L q D A (q.under A)

theorem ramificationIdxIn_under_decompositionField (hp : p ≠ ⊥) :
    (q.under (integralClosure R (decompositionField q :
      IntermediateField K L))).ramificationIdxIn S = p.ramificationIdxIn S := by
  let D : IntermediateField K L := decompositionField q
  let A := integralClosure R D
  letI : IsDomain S := Function.Injective.isDomain (algebraMap S L)
    (IsIntegralClosure.algebraMap_injective S R L)
  letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  letI : IsFractionRing A D := IsIntegralClosure.isFractionRing_of_finite_extension R K D A
  letI : IsDecompositionField K L q D := by
    unfold D Ideal.decompositionField Ideal.decompositionGroup IntermediateField.fixedField
    infer_instance
  letI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  letI : IsDedekindDomain A := integralClosure.isDedekindDomain R K D
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  letI : Algebra.IsIntegral A S := Algebra.IsIntegral.tower_top R
  letI : Module.IsTorsionFree R L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  letI : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree (A := S) R L
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : Module.Finite R A := IsIntegralClosure.finite R K D A
  letI : (q.under A).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) q
  exact IsDecompositionField.ramificationIdxIn_eq R K L (p := p) q D A (q.under A) hp

theorem inertiaDegIn_under_decompositionField (hp : p ≠ ⊥) :
    (q.under (integralClosure R (decompositionField q :
      IntermediateField K L))).inertiaDegIn S = p.inertiaDegIn S := by
  let D : IntermediateField K L := decompositionField q
  let A := integralClosure R D
  letI : IsDomain S := Function.Injective.isDomain (algebraMap S L)
    (IsIntegralClosure.algebraMap_injective S R L)
  letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  letI : IsFractionRing A D := IsIntegralClosure.isFractionRing_of_finite_extension R K D A
  letI : IsDecompositionField K L q D := by
    unfold D Ideal.decompositionField Ideal.decompositionGroup IntermediateField.fixedField
    infer_instance
  letI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  letI : IsDedekindDomain A := integralClosure.isDedekindDomain R K D
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  letI : Algebra.IsIntegral A S := Algebra.IsIntegral.tower_top R
  letI : Module.IsTorsionFree R L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  letI : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree (A := S) R L
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : Module.Finite R A := IsIntegralClosure.finite R K D A
  letI : (q.under A).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) q
  exact IsDecompositionField.inertiaDegIn_eq R K L (p := p) q D A (q.under A) hp

end Ideal

open Ideal
