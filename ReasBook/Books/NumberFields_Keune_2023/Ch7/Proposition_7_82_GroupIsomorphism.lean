/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Remark_7_81
public import Mathlib.GroupTheory.QuotientGroup.Basic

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

/-- Normality of the denominator `(N ⊓ H).subgroupOf H`: the subgroup `N ⊓ H` intersected with
`H` is normal in `H` whenever `N` is normal. -/
instance instSubgroupOfInfNormal (N : Subgroup Gal(L/K)) [N.Normal]
    (H : Subgroup Gal(L/K)) : Subgroup.Normal ((N ⊓ H).subgroupOf H) := by
  have hn : N.Normal := inferInstance
  constructor
  intro x hx g
  change (x.val ∈ N ∧ x.val ∈ H) at hx
  change ((g * x * g⁻¹ : H).val ∈ N ∧ (g * x * g⁻¹ : H).val ∈ H)
  exact ⟨hn.conj_mem x.val hx.1 g.val, (g * x * g⁻¹ : H).property⟩

/-- Restriction of an element of the decomposition group `Z_K(q)` along
`AlgEquiv.restrictNormalHom (fixedField N)`, landing in the decomposition group `Z_K(q^N)` of the
restricted prime `q^N = q.under S'`. -/
noncomputable def stabilizerRestriction
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    MulAction.stabilizer Gal(L/K) q →* MulAction.stabilizer Gal(IntermediateField.fixedField N/K)
      (q.under S') where
  toFun σ := ⟨AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) (σ : Gal(L/K)),
    (mem_stabilizer_map_restrictNormalHom_iff q (IntermediateField.fixedField N) S'
      h_canon h_canon' h_restrict
      (AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) (σ : Gal(L/K)))).mpr
      ⟨σ, σ.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' σ τ := Subtype.ext (map_mul _ _ _)

theorem inertiaRestriction_mem
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s)
    {σ : Gal(L/K)} (hσ : σ ∈ q.inertia Gal(L/K)) :
    AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ ∈
      (q.under S').inertia Gal(IntermediateField.fixedField N/K) :=
  (mem_inertia_map_restrictNormalHom_iff q (IntermediateField.fixedField N) S'
      h_canon h_canon' h_restrict
      (AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ)).mpr ⟨σ, hσ, rfl⟩

theorem stabilizerRestriction_mem
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s)
    {σ : Gal(L/K)} (hσ : σ ∈ MulAction.stabilizer Gal(L/K) q) :
    AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ ∈
      MulAction.stabilizer Gal(IntermediateField.fixedField N/K) (q.under S') :=
  (mem_stabilizer_map_restrictNormalHom_iff q (IntermediateField.fixedField N) S'
      h_canon h_canon' h_restrict
      (AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ)).mpr ⟨σ, hσ, rfl⟩

/-- Restriction of an element of the inertia group `T_K(q)` along
`AlgEquiv.restrictNormalHom (fixedField N)`, landing in the inertia group `T_K(q^N)` of the
restricted prime `q^N = q.under S'`. -/
noncomputable def inertiaRestriction
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    q.inertia Gal(L/K) →* (q.under S').inertia Gal(IntermediateField.fixedField N/K) where
  toFun σ := ⟨AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) (σ : Gal(L/K)),
    (mem_inertia_map_restrictNormalHom_iff q (IntermediateField.fixedField N) S'
      h_canon h_canon' h_restrict
      (AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) (σ : Gal(L/K)))).mpr
      ⟨σ, σ.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' σ τ := Subtype.ext (map_mul _ _ _)

theorem stabilizerSurjective
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    Function.Surjective
      (stabilizerRestriction q N S' h_canon h_canon' h_restrict) := by
  intro τ
  obtain ⟨σ, hσ, hEq⟩ := (Ideal.mem_stabilizer_map_restrictNormalHom_iff q (IntermediateField.fixedField N) S' h_canon h_canon' h_restrict τ.val).mp τ.property
  exact ⟨⟨σ, hσ⟩, Subtype.ext hEq⟩

theorem inertiaSurjective
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    Function.Surjective
      (inertiaRestriction q N S' h_canon h_canon' h_restrict) := by
  intro τ
  obtain ⟨σ, hσ, hEq⟩ := (Ideal.mem_inertia_map_restrictNormalHom_iff q (IntermediateField.fixedField N) S' h_canon h_canon' h_restrict τ.val).mp τ.property
  exact ⟨⟨σ, hσ⟩, Subtype.ext hEq⟩

theorem stabilizerRestriction_ker
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    (N ⊓ MulAction.stabilizer Gal(L/K) q).subgroupOf (MulAction.stabilizer Gal(L/K) q) =
      (stabilizerRestriction q N S' h_canon h_canon' h_restrict).ker := by
  let f : Gal(L/K) →* Gal((IntermediateField.fixedField N)/K) := AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)
  have hk : f.ker = N := by
    exact (IntermediateField.fixedField N).restrictNormalHom_ker.trans (IntermediateField.fixingSubgroup_fixedField N)
  apply Subgroup.ext
  intro σ
  change (σ.val ∈ N ∧ σ.val ∈ MulAction.stabilizer Gal(L/K) q) ↔ σ ∈ (stabilizerRestriction q N S' h_canon h_canon' h_restrict).ker
  rw [MonoidHom.mem_ker]
  have hm : σ.val ∈ N ↔ f σ.val = 1 := by
    rw [← MonoidHom.mem_ker, hk]
  constructor
  · intro h
    apply Subtype.ext
    exact hm.mp h.1
  · intro h
    exact ⟨hm.mpr (congrArg Subtype.val h), σ.property⟩

theorem inertiaRestriction_ker
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    (N ⊓ q.inertia Gal(L/K)).subgroupOf (q.inertia Gal(L/K)) =
      (inertiaRestriction q N S' h_canon h_canon' h_restrict).ker := by
  let f : Gal(L/K) →* Gal((IntermediateField.fixedField N)/K) := AlgEquiv.restrictNormalHom (IntermediateField.fixedField N)
  have hk : f.ker = N := by
    exact (IntermediateField.fixedField N).restrictNormalHom_ker.trans (IntermediateField.fixingSubgroup_fixedField N)
  apply Subgroup.ext
  intro σ
  change (σ.val ∈ N ∧ σ.val ∈ q.inertia Gal(L/K)) ↔ σ ∈ (inertiaRestriction q N S' h_canon h_canon' h_restrict).ker
  rw [MonoidHom.mem_ker]
  have hm : σ.val ∈ N ↔ f σ.val = 1 := by
    rw [← MonoidHom.mem_ker, hk]
  constructor
  · intro h
    apply Subtype.ext
    exact hm.mp h.1
  · intro h
    exact ⟨hm.mpr (congrArg Subtype.val h), σ.property⟩

noncomputable def stabilizerOnQuotient
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    MulAction.stabilizer Gal(L/K) q ⧸
        (N ⊓ MulAction.stabilizer Gal(L/K) q).subgroupOf (MulAction.stabilizer Gal(L/K) q) ≃*
      MulAction.stabilizer Gal(IntermediateField.fixedField N/K) (q.under S') :=
  QuotientGroup.liftEquiv
    ((N ⊓ MulAction.stabilizer Gal(L/K) q).subgroupOf (MulAction.stabilizer Gal(L/K) q))
    (stabilizerSurjective q N S' h_canon h_canon' h_restrict)
    (stabilizerRestriction_ker q N S' h_canon h_canon' h_restrict)

/-- The analogous induced quotient isomorphism for the inertia group:
`T_K(q)/(N ∩ T_K(q)) ≃* T_K(q^N)` for the inertia group `T_K(q) = q.inertia Gal(L/K)`. -/
noncomputable def inertiaOnQuotient
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    q.inertia Gal(L/K) ⧸ (N ⊓ q.inertia Gal(L/K)).subgroupOf (q.inertia Gal(L/K)) ≃*
      (q.under S').inertia Gal(IntermediateField.fixedField N/K) :=
  QuotientGroup.liftEquiv
    ((N ⊓ q.inertia Gal(L/K)).subgroupOf (q.inertia Gal(L/K)))
    (inertiaSurjective q N S' h_canon h_canon' h_restrict)
    (inertiaRestriction_ker q N S' h_canon h_canon' h_restrict)

/-- On the class of `σ ∈ Z_K(q)`, `stabilizerOnQuotient` is the restriction
`AlgEquiv.restrictNormalHom (fixedField N) σ`. -/
theorem stabilizerOnQuotient_apply
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s)
    (σ : MulAction.stabilizer Gal(L/K) q) :
    stabilizerOnQuotient q N S' h_canon h_canon' h_restrict
        (QuotientGroup.mk σ) =
      stabilizerRestriction q N S' h_canon h_canon' h_restrict σ := by
  rfl

/-- On the class of `σ ∈ T_K(q)`, `inertiaOnQuotient` is the restriction
`AlgEquiv.restrictNormalHom (fixedField N) σ`. -/
theorem inertiaOnQuotient_apply
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s)
    (σ : q.inertia Gal(L/K)) :
    inertiaOnQuotient q N S' h_canon h_canon' h_restrict
        (QuotientGroup.mk σ) =
      inertiaRestriction q N S' h_canon h_canon' h_restrict σ := by
  rfl

/-- The denominator of `stabilizerOnQuotient` is exactly `N ∩ Z_K(q)`: the kernel of the induced
map on the decomposition group quotient is trivial. -/
theorem stabilizerOnQuotient_ker
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    ((stabilizerOnQuotient q N S' h_canon h_canon' h_restrict).toMonoidHom.ker :
        Subgroup (MulAction.stabilizer Gal(L/K) q ⧸
          (N ⊓ MulAction.stabilizer Gal(L/K) q).subgroupOf
            (MulAction.stabilizer Gal(L/K) q))) = ⊥ := by
  exact (MonoidHom.ker_eq_bot_iff _).mpr (Ideal.stabilizerOnQuotient q N S' h_canon h_canon' h_restrict).injective

/-- The denominator of `inertiaOnQuotient` is exactly `N ∩ T_K(q)`: the kernel of the induced
map on the inertia group quotient is trivial. -/
theorem inertiaOnQuotient_ker
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    ((inertiaOnQuotient q N S' h_canon h_canon' h_restrict).toMonoidHom.ker :
        Subgroup (q.inertia Gal(L/K) ⧸
          (N ⊓ q.inertia Gal(L/K)).subgroupOf (q.inertia Gal(L/K)))) = ⊥ := by
  exact (MonoidHom.ker_eq_bot_iff _).mpr (Ideal.inertiaOnQuotient q N S' h_canon h_canon' h_restrict).injective

/-- `stabilizerOnQuotient` is a bijection between the quotient of the decomposition group and the
decomposition group of the restricted prime. -/
theorem stabilizerOnQuotient_bijective
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    Function.Bijective
      (stabilizerOnQuotient q N S' h_canon h_canon' h_restrict) := by
  exact (Ideal.stabilizerOnQuotient q N S' h_canon h_canon' h_restrict).bijective

/-- `inertiaOnQuotient` is a bijection between the quotient of the inertia group and the inertia
group of the restricted prime. -/
theorem inertiaOnQuotient_bijective
    (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    Function.Bijective (inertiaOnQuotient q N S' h_canon h_canon' h_restrict) := by
  exact (Ideal.inertiaOnQuotient q N S' h_canon h_canon' h_restrict).bijective

end Ideal
