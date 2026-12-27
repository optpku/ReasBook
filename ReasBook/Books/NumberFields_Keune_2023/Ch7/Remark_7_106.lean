/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RamificationInertia.Inertia

/-! # Proposition 7.54 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
  [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S] [SMulDistribClass Gal(L/K) S L]

theorem ncard_primesOver_fixedField_inertiaDeg_eq_one_eq_relIndex_normalizer
    {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥) {q : Ideal S} [q.IsMaximal] [q.LiesOver p] :
    ({𝔓 ∈ p.primesOver (integralClosure R (IntermediateField.fixedField (MulAction.stabilizer Gal(L/K) q))) |
        𝔓.ramificationIdx R = 1 ∧ 𝔓.inertiaDeg R = 1}).ncard =
      (MulAction.stabilizer Gal(L/K) q).relIndex
        (Subgroup.normalizer (MulAction.stabilizer Gal(L/K) q)) :=
by
  classical
  let Z := MulAction.stabilizer Gal(L/K) q
  let N := Subgroup.normalizer (Z : Set Gal(L/K))
  let F := IntermediateField.fixedField Z
  let A := integralClosure R F
  haveI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  letI : Algebra A S := (closureMap (R := R) (S := S) F).toRingHom.toAlgebra
  haveI : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq fun a ↦ (closureMap (R := R) (S := S) F).commutes a |>.symm
  haveI : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq fun a ↦ (closureMap_alg (R := R) (S := S) F a).symm
  haveI : IsDomain S := (IsIntegralClosure.equiv R S L (integralClosure R L)).toMulEquiv.isDomain _
  haveI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  haveI : IsDedekindDomain A := integralClosure.isDedekindDomain R K F
  haveI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  haveI : IsFractionRing A F := IsIntegralClosure.isFractionRing_of_finite_extension R K F A
  haveI : Module.Finite R S := IsIntegralClosure.finite R K L S
  haveI : Module.Finite R A := IsIntegralClosure.finite R K F A
  haveI : Module.Finite A S := Module.Finite.of_restrictScalars_finite R A S
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 <| by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  haveI : Module.IsTorsionFree R L := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  haveI : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree (A := S) R L
  haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  haveI : FaithfulSMul A S := Algebra.IsAlgebraic.faithfulSMul_tower_top R A S
  haveI : Module.IsTorsionFree A S := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  haveI : Algebra.IsIntegral A S := Algebra.IsIntegral.tower_top R
  haveI : IsGaloisGroup Gal(L/K) R S := IsGaloisGroup.of_isFractionRing _ _ _ K L
  haveI : IsGaloisGroup F.fixingSubgroup F L :=
    IsGaloisGroup.of_mulEquiv_algEquiv (IntermediateField.fixingSubgroupEquiv F) (fun _ _ ↦ rfl)
  haveI : IsGaloisGroup F.fixingSubgroup A S := IsGaloisGroup.of_isFractionRing _ A S F L
  have hF : F.fixingSubgroup = Z := IntermediateField.fixingSubgroup_fixedField Z
  have hnormal (g : Gal(L/K)) :
      g ∈ N ↔ MulAction.stabilizer Gal(L/K) (g • q) ≤ F.fixingSubgroup := by
    rw [hF, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    change g ∈ N ↔ Z.map (MulAut.conj g) ≤ Z
    constructor
    · intro h
      rw [Subgroup.mem_normalizer_iff_map_conj_eq.mp h]
    · intro h
      have hcard : Nat.card (Z.map (MulAut.conj g).toMonoidHom) = Nat.card Z := by
        exact Nat.card_congr (Subgroup.equivMapOfInjective Z _ (MulAut.conj g).injective).symm.toEquiv
      exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr (Subgroup.eq_of_le_of_card_ge h hcard.ge)
  let P : Set (Ideal A) := {r ∈ p.primesOver A | r.ramificationIdx R = 1 ∧ r.inertiaDeg R = 1}
  have hpreserve (g : Gal(L/K)) : g • q ∈ p.primesOver S := by
    haveI : SMulCommClass Gal(L/K) R S := IsGaloisGroup.commutes
    exact ⟨inferInstance, inferInstance⟩
  have hcontract (I : Ideal S) (hI : I ∈ p.primesOver S)
      (hs : MulAction.stabilizer Gal(L/K) I ≤ F.fixingSubgroup) : I.under A ∈ P := by
    haveI := hI.1
    haveI := hI.2
    haveI : I.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal I p
    haveI : I.LiesOver (I.under A) := ⟨rfl⟩
    haveI : (I.under A).IsPrime := Ideal.IsPrime.comap _
    haveI : (I.under A).LiesOver p := Ideal.LiesOver.tower_bot I (I.under A) p
    exact ⟨⟨inferInstance,inferInstance⟩, (primesOver_fixingSubgroup_local hp I F).2.mpr hs⟩
  let f : MulAction.orbit N q → P := fun I ↦
    ⟨I.1.under A, by
      obtain ⟨g, hg⟩ := I.2
      rw [← hg]
      exact hcontract _ (hpreserve g.1) ((hnormal g.1).mp g.2)⟩
  have hf_inj : Function.Injective f := by
    intro I J h
    apply Subtype.ext
    have hr : I.1.under A = J.1.under A := congrArg Subtype.val h
    obtain ⟨g, hg⟩ := I.2
    obtain ⟨g', hg'⟩ := J.2
    have hI : I.1 ∈ p.primesOver S := hg ▸ hpreserve g.1
    have hJ : J.1 ∈ p.primesOver S := hg' ▸ hpreserve g'.1
    haveI := hI.1
    haveI := hJ.1
    haveI : I.1.LiesOver (I.1.under A) := ⟨rfl⟩
    haveI : J.1.LiesOver (I.1.under A) := ⟨hr⟩
    obtain ⟨s, hs⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (I.1.under A) I.1 J.1 F.fixingSubgroup
    have hz : MulAction.stabilizer Gal(L/K) I.1 = Z := by
      have hh : (g : Gal(L/K)) • q = I.1 := hg
      rw [← hh, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact Subgroup.mem_normalizer_iff_map_conj_eq.mp g.2
    have hsmem : s.1 ∈ MulAction.stabilizer Gal(L/K) I.1 := by
      rw [hz]
      exact hF ▸ s.2
    exact (MulAction.mem_stabilizer_iff.mp hsmem).symm.trans hs
  have hf_surj : Function.Surjective f := by
    intro r
    haveI := r.2.1.1
    haveI := r.2.1.2
    haveI : r.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal r.1 p
    obtain ⟨I,hImax,hIr⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) r.1
    haveI : I.LiesOver p := Ideal.LiesOver.trans I r.1 p
    obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p q I Gal(L/K)
    have hIeq : I.under A = r.1 := (Ideal.over_def I r.1).symm
    have hs : MulAction.stabilizer Gal(L/K) I ≤ F.fixingSubgroup :=
      (primesOver_fixingSubgroup_local hp I F).2.mp (by
        change (I.under A).ramificationIdx R = 1 ∧ (I.under A).inertiaDeg R = 1
        rw [hIeq]
        exact r.2.2)
    have hgN : g ∈ N := (hnormal g).mpr (hg ▸ hs)
    refine ⟨⟨I, ⟨⟨g,hgN⟩,hg⟩⟩, Subtype.ext hIeq⟩
  change Nat.card P = Nat.card (N ⧸ Z.subgroupOf N)
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj,hf_surj⟩)]
  exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer N q)

end Ideal
