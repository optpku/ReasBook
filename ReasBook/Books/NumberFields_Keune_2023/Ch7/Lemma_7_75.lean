/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.FieldTheory.Galois.Basic

/-! # Lemma 7.39 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch7
open scoped Pointwise

theorem prime_totally_ramifies_over_inertia_field
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L]
    [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
    [IsIntegralClosure S R L] [MulSemiringAction Gal(L/K) S] [SMulDistribClass Gal(L/K) S L]
    [IsGaloisGroup Gal(L/K) R S] (q : Ideal S) [q.IsMaximal] (hq : q ≠ ⊥)
    (F : IntermediateField K L) (hF : F = IntermediateField.fixedField (q.inertia Gal(L/K)))
    {A : Type*} [CommRing A] [Algebra R A] [Algebra A F] [IsScalarTower R A F]
    [IsIntegralClosure A R F] [Algebra A S] [Algebra A L] [IsScalarTower R A S]
    [IsScalarTower A F L] [IsScalarTower A S L] :
    (q.under A).primesOver S = {q} ∧ q.ramificationIdx A = Module.finrank F L := by
  subst F
  let H := q.inertia Gal(L/K)
  let F : IntermediateField K L := IntermediateField.fixedField H
  let pA := q.under A
  letI : IsDomain S := Function.Injective.isDomain (algebraMap S L) (IsIntegralClosure.algebraMap_injective S R L)
  letI : IsDomain A := Function.Injective.isDomain (algebraMap A F) (IsIntegralClosure.algebraMap_injective A R F)
  letI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  letI : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain R K F A
  letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  letI : IsFractionRing A F := IsIntegralClosure.isFractionRing_of_finite_extension R K F A
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : Module.Finite R A := IsIntegralClosure.finite R K F A
  letI : Module.Finite A S := Module.Finite.right R A S
  letI : Ring.HasFiniteQuotients A := Ring.HasFiniteQuotients.of_module_finite R A
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  letI : Algebra.IsIntegral A S := Algebra.IsIntegral.tower_top R
  letI : pA.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) q
  letI : Finite (A ⧸ pA) := Ring.HasFiniteQuotients.finiteQuotient (Ideal.under_ne_bot A hq)
  letI : Module.IsTorsionFree A S := Module.isTorsionFree_iff_algebraMap_injective.mpr <| by
    apply Function.Injective.of_comp (f := algebraMap S L) (g := algebraMap A S)
    change Function.Injective ((algebraMap S L).comp (algebraMap A S))
    rw [← IsScalarTower.algebraMap_eq A S L, IsScalarTower.algebraMap_eq A F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective A F)
  letI : IsGaloisGroup H F L :=
    show IsGaloisGroup H (FixedPoints.intermediateField H : IntermediateField K L) L from inferInstance
  letI : IsGaloisGroup H A S := IsGaloisGroup.of_isFractionRing H A S F L
  constructor
  · apply Set.ext
    intro Q
    change (Q.IsPrime ∧ Q.LiesOver pA) ↔ Q = q
    constructor
    · rintro ⟨hp, hl⟩
      letI : Q.IsPrime := hp
      letI : Q.LiesOver pA := hl
      obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup pA q Q H
      have hfix : σ • q = q := by
        change (σ : Gal(L/K)) • q = q
        exact Ideal.inertia_le_stabilizer q σ.property
      exact hσ.symm.trans hfix
    · intro h
      subst Q
      exact ⟨inferInstance, inferInstance⟩
  · have htop : q.inertia H = ⊤ := by
      have heq := AddSubgroup.subgroupOf_inertia (G := Gal(L/K)) q.toAddSubgroup H
      exact heq.symm.trans (Subgroup.subgroupOf_self H)
    have hcard : Nat.card (q.inertia H) = Nat.card H := by
      rw [htop, Subgroup.card_top]
    calc
      q.ramificationIdx A = pA.ramificationIdxIn S := (Ideal.ramificationIdxIn_eq_ramificationIdx pA q H).symm
      _ = Nat.card (q.inertia H) := (Ideal.card_inertia_eq_ramificationIdxIn (G := H) pA q).symm
      _ = Nat.card H := hcard
      _ = Module.finrank F L := IsGaloisGroup.card_eq_finrank H F L

end NumberFieldText.Ch7
