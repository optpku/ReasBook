/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

universe u v w x y

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
  [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S]

theorem stabilizer_map_restrictNormalHom (q : Ideal S) [q.IsMaximal]
    (L' : IntermediateField K L) [IsGalois K L'] (S' : Type y) [CommRing S']
    [Algebra R S'] [Algebra S' L'] [IsScalarTower R S' L'] [IsIntegralClosure S' R L']
    [Algebra S' S] [IsScalarTower R S' S] [MulSemiringAction Gal(L'/K) S']
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(L'/K)) (x : S'), τ • x = galRestrict R K L' S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom L' σ) • s) = σ • algebraMap S' S s) :
    (MulAction.stabilizer Gal(L/K) q).map (AlgEquiv.restrictNormalHom L') =
      MulAction.stabilizer Gal(L'/K) (q.under S') := by
  let H := L'.fixingSubgroup
  have hker (g : H) : AlgEquiv.restrictNormalHom L' (g : Gal(L/K)) = 1 := by
    change (g : Gal(L/K)) ∈ (AlgEquiv.restrictNormalHom L').ker
    rw [L'.restrictNormalHom_ker]
    exact g.property
  have hm (g : Gal(L/K)) (x : S) : x ∈ g • q ↔ g⁻¹ • x ∈ q := by
    apply Ideal.mem_pointwise_smul_iff_inv_smul_mem
  have hm' (g : Gal(L'/K)) (x : S') : x ∈ g • q.under S' ↔ g⁻¹ • x ∈ q.under S' := by
    apply Ideal.mem_pointwise_smul_iff_inv_smul_mem
  have hu (g : Gal(L/K)) : (g • q).under S' = AlgEquiv.restrictNormalHom L' g • q.under S' := by
    ext x
    change algebraMap S' S x ∈ g • q ↔ x ∈ AlgEquiv.restrictNormalHom L' g • q.under S'
    rw [hm, hm']
    change g⁻¹ • algebraMap S' S x ∈ q ↔ algebraMap S' S ((AlgEquiv.restrictNormalHom L' g)⁻¹ • x) ∈ q
    rw [← map_inv, h_restrict]
  apply le_antisymm
  · intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hτ
    rw [MulAction.mem_stabilizer_iff] at hσ ⊢
    rw [← hu, hσ]
  · intro τ hτ
    rw [MulAction.mem_stabilizer_iff] at hτ
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := ↥L') L τ
    have hc (g : H) (x : S) : algebraMap S L (g • x) = g • algebraMap S L x := by
      change algebraMap S L ((g : Gal(L/K)) • x) = (g : Gal(L/K)) (algebraMap S L x)
      rw [h_canon, algebraMap_galRestrict_apply]
    letI : SMulDistribClass H S L := by
      refine ⟨fun g x y => ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hc]
    letI : IsGaloisGroup H S' S := by
      letI : IsDomain S := Function.Injective.isDomain (algebraMap S L)
        (IsIntegralClosure.algebraMap_injective S R L)
      letI : IsDomain S' := Function.Injective.isDomain (algebraMap S' (↥L'))
        (IsIntegralClosure.algebraMap_injective S' R (↥L'))
      letI : IsDedekindDomain S' := IsIntegralClosure.isDedekindDomain R K (↥L') S'
      letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
      letI : IsFractionRing S' (↥L') := IsIntegralClosure.isFractionRing_of_finite_extension R K (↥L') S'
      letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
      letI : Algebra.IsIntegral S' S := Algebra.IsIntegral.tower_top R
      let f := galLift K (↥L') L (IsScalarTower.toAlgHom R S' S)
      have hF := AlgHom.fieldRange_of_normal f
      have hSet : Set.range f = (L' : Set L) :=
        f.coe_fieldRange.symm.trans (congrArg (fun E : IntermediateField K L ↦ (E : Set L)) hF)
      letI fAlgebra : Algebra (↥L') L := f.toRingHom.toAlgebra
      letI : SMul (↥L') L := fAlgebra.toSMul
      letI : IsScalarTower K (↥L') L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
      letI : Algebra S' L := ((algebraMap S L).comp (algebraMap S' S)).toAlgebra
      letI : IsScalarTower S' S L := IsScalarTower.of_algebraMap_eq' rfl
      letI : IsScalarTower S' (↥L') L :=
        IsScalarTower.of_algebraMap_eq fun a ↦
          (galLift_algebraMap_apply K (↥L') L (IsScalarTower.toAlgHom R S' S) a).symm
      letI : IsGaloisGroup H (↥L') L := by
        change IsGaloisGroup (fixingSubgroup (Gal(L/K)) (L' : Set L)) (↥L') L
        rw [← hSet]
        exact IsGaloisGroup.of_isScalarTower (Gal(L/K)) K L (↥L')
      exact IsGaloisGroup.of_isFractionRing H S' S (↥L') L
    letI : (σ • q).IsPrime := by
      have he : σ • q = Ideal.comap (MulSemiringAction.toRingHom (Gal(L/K)) S σ⁻¹) q := by
        ext x
        exact hm σ x
      rw [he]
      infer_instance
    letI : (σ • q).LiesOver (q.under S') := ⟨by rw [hu, hσ, hτ]⟩
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (q.under S') (σ • q) q H
    refine Subgroup.mem_map.mpr ⟨(g : Gal(L/K)) * σ, ?_, ?_⟩
    · rw [MulAction.mem_stabilizer_iff, mul_smul]
      exact hg
    · rw [map_mul, hker, one_mul, hσ]

theorem inertia_map_restrictNormalHom (q : Ideal S) [q.IsMaximal]
    (L' : IntermediateField K L) [IsGalois K L'] (S' : Type y) [CommRing S']
    [Algebra R S'] [Algebra S' L'] [IsScalarTower R S' L'] [IsIntegralClosure S' R L']
    [Algebra S' S] [IsScalarTower R S' S] [MulSemiringAction Gal(L'/K) S']
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(L'/K)) (x : S'), τ • x = galRestrict R K L' S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom L' σ) • s) = σ • algebraMap S' S s) :
    (q.inertia Gal(L/K)).map (AlgEquiv.restrictNormalHom L') =
      (q.under S').inertia Gal(L'/K) := by
  let H := L'.fixingSubgroup
  have hker (g : H) : AlgEquiv.restrictNormalHom L' (g : Gal(L/K)) = 1 := by
    change (g : Gal(L/K)) ∈ (AlgEquiv.restrictNormalHom L').ker
    rw [L'.restrictNormalHom_ker]
    exact g.property
  apply le_antisymm
  · intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hτ
    change ∀ x : S, σ • x - x ∈ q at hσ
    change ∀ a : S', AlgEquiv.restrictNormalHom L' σ • a - a ∈ q.under S'
    intro a
    change algebraMap S' S (AlgEquiv.restrictNormalHom L' σ • a - a) ∈ q
    rw [map_sub, h_restrict]
    exact hσ _
  · intro τ hτ
    have hle : (q.under S').inertia Gal(L'/K) ≤ MulAction.stabilizer Gal(L'/K) (q.under S') := by
      apply Ideal.inertia_le_stabilizer
    have ht := hle hτ
    have hstab : (MulAction.stabilizer Gal(L/K) q).map (AlgEquiv.restrictNormalHom L') = MulAction.stabilizer Gal(L'/K) (q.under S') := by
      exact Ideal.stabilizer_map_restrictNormalHom q L' S' h_canon h_canon' h_restrict
    rw [← hstab] at ht
    obtain ⟨σ, hσ, hστ⟩ := Subgroup.mem_map.mp ht
    change ∀ a : S', τ • a - a ∈ q.under S' at hτ
    have hc (g : H) (x : S) : algebraMap S L (g • x) = g • algebraMap S L x := by
      change algebraMap S L ((g : Gal(L/K)) • x) = (g : Gal(L/K)) (algebraMap S L x)
      rw [h_canon, algebraMap_galRestrict_apply]
    letI : SMulDistribClass H S L := by
      refine ⟨fun g x y => ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hc]
    letI : IsGaloisGroup H S' S := by
      letI : IsDomain S := Function.Injective.isDomain (algebraMap S L)
        (IsIntegralClosure.algebraMap_injective S R L)
      letI : IsDomain S' := Function.Injective.isDomain (algebraMap S' (↥L'))
        (IsIntegralClosure.algebraMap_injective S' R (↥L'))
      letI : IsDedekindDomain S' := IsIntegralClosure.isDedekindDomain R K (↥L') S'
      letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
      letI : IsFractionRing S' (↥L') := IsIntegralClosure.isFractionRing_of_finite_extension R K (↥L') S'
      letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
      letI : Algebra.IsIntegral S' S := Algebra.IsIntegral.tower_top R
      let f := galLift K (↥L') L (IsScalarTower.toAlgHom R S' S)
      have hF := AlgHom.fieldRange_of_normal f
      have hSet : Set.range f = (L' : Set L) :=
        f.coe_fieldRange.symm.trans (congrArg (fun E : IntermediateField K L ↦ (E : Set L)) hF)
      letI fAlgebra : Algebra (↥L') L := f.toRingHom.toAlgebra
      letI : SMul (↥L') L := fAlgebra.toSMul
      letI : IsScalarTower K (↥L') L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
      letI : Algebra S' L := ((algebraMap S L).comp (algebraMap S' S)).toAlgebra
      letI : IsScalarTower S' S L := IsScalarTower.of_algebraMap_eq' rfl
      letI : IsScalarTower S' (↥L') L :=
        IsScalarTower.of_algebraMap_eq fun a ↦
          (galLift_algebraMap_apply K (↥L') L (IsScalarTower.toAlgHom R S' S) a).symm
      letI : IsGaloisGroup H (↥L') L := by
        change IsGaloisGroup (fixingSubgroup (Gal(L/K)) (L' : Set L)) (↥L') L
        rw [← hSet]
        exact IsGaloisGroup.of_isScalarTower (Gal(L/K)) K L (↥L')
      exact IsGaloisGroup.of_isFractionRing H S' S (↥L') L
    letI : SMulCommClass Gal(L/K) R S := by
      refine ⟨fun g r x => ?_⟩
      rw [h_canon, h_canon, map_smul]
    let p := q.under S'
    let d : MulAction.stabilizer Gal(L/K) q := ⟨σ, hσ⟩
    let e₀ := Ideal.Quotient.stabilizerHom q (q.under R) (Gal(L/K)) d
    have he₀ (x : S) : e₀ (Ideal.Quotient.mk q x) = Ideal.Quotient.mk q (σ • x) := by
      exact Ideal.Quotient.stabilizerHom_apply q (q.under R) (Gal(L/K)) d x
    have hfix (z : S' ⧸ p) : e₀ (algebraMap (S' ⧸ p) (S ⧸ q) z) = algebraMap (S' ⧸ p) (S ⧸ q) z := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver q p, he₀, ← h_restrict, hστ, Ideal.Quotient.eq, ← map_sub]
      exact hτ a
    let e : (S ⧸ q) ≃ₐ[S' ⧸ p] (S ⧸ q) := AlgEquiv.ofRingEquiv (f := e₀.toRingEquiv) hfix
    obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective H p q e.symm
    refine Subgroup.mem_map.mpr ⟨(g.val : Gal(L/K)) * σ, ?_, ?_⟩
    · change ∀ x : S, ((g.val : Gal(L/K)) * σ) • x - x ∈ q
      intro x
      rw [mul_smul, ← Ideal.Quotient.eq]
      calc
        _ = Ideal.Quotient.stabilizerHom q p H g (Ideal.Quotient.mk q (σ • x)) :=
          (Ideal.Quotient.stabilizerHom_apply q p H g (σ • x)).symm
        _ = Ideal.Quotient.mk q x := by
          rw [hg, ← he₀]
          exact e.symm_apply_apply _
    · rw [map_mul, hker, one_mul, hστ]

theorem mem_stabilizer_map_restrictNormalHom_iff (q : Ideal S) [q.IsMaximal]
    (L' : IntermediateField K L) [IsGalois K L'] (S' : Type y) [CommRing S']
    [Algebra R S'] [Algebra S' L'] [IsScalarTower R S' L'] [IsIntegralClosure S' R L']
    [Algebra S' S] [IsScalarTower R S' S] [MulSemiringAction Gal(L'/K) S']
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(L'/K)) (x : S'), τ • x = galRestrict R K L' S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom L' σ) • s) = σ • algebraMap S' S s)
    (τ : Gal(L'/K)) :
    τ ∈ MulAction.stabilizer Gal(L'/K) (q.under S') ↔
      ∃ σ : Gal(L/K), σ ∈ MulAction.stabilizer Gal(L/K) q ∧
        AlgEquiv.restrictNormalHom L' σ = τ := by
  rw [← Ideal.stabilizer_map_restrictNormalHom q L' S' h_canon h_canon' h_restrict]
  exact Subgroup.mem_map

theorem mem_inertia_map_restrictNormalHom_iff (q : Ideal S) [q.IsMaximal]
    (L' : IntermediateField K L) [IsGalois K L'] (S' : Type y) [CommRing S']
    [Algebra R S'] [Algebra S' L'] [IsScalarTower R S' L'] [IsIntegralClosure S' R L']
    [Algebra S' S] [IsScalarTower R S' S] [MulSemiringAction Gal(L'/K) S']
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(L'/K)) (x : S'), τ • x = galRestrict R K L' S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom L' σ) • s) = σ • algebraMap S' S s)
    (τ : Gal(L'/K)) :
    τ ∈ (q.under S').inertia Gal(L'/K) ↔
      ∃ σ : Gal(L/K), σ ∈ q.inertia Gal(L/K) ∧
        AlgEquiv.restrictNormalHom L' σ = τ := by
  rw [← Ideal.inertia_map_restrictNormalHom q L' S' h_canon h_canon' h_restrict]
  exact Subgroup.mem_map

end Ideal
