/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_12
public import NumberFields_Keune_2023.Ch14.Corollary_14_63
public import NumberFields_Keune_2023.Ch14.Definition_14_61
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFDescent
open Modulus NFChange NFTransport NFReciprocity IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {K F L M : Type u} [Field K] [Field F] [Field L] [Field M]
  [NumberField K] [NumberField F] [NumberField L] [NumberField M]
set_option maxHeartbeats 2000000 in
/-- Compare two ray characters at a common modulus, without identifying
the (possibly different) infinite parts of their initial moduli. -/
lemma common {m n : Modulus K} (χ : DirichletChar K m) (ψ : DirichletChar K n)
    (h : ∀ (I : m.coprimeSubgroup) (J : n.coprimeSubgroup), I.val = J.val →
      χ (RayClassGroup.mk m I) = ψ (RayClassGroup.mk n J)) :
    rayCharacterPullback m χ = rayCharacterPullback n ψ := by
  have hm : m ≤ m ⊔ n := le_sup_left
  have hn : n ≤ m ⊔ n := le_sup_right
  rw [← NFCharacter.pullback_transition hm, ← NFCharacter.pullback_transition hn]
  apply congrArg (rayCharacterPullback _)
  apply MonoidHom.ext
  intro z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
  exact h ⟨_,coprimeSubgroup_le hm a.property⟩ ⟨_,coprimeSubgroup_le hn a.property⟩ rfl

variable [Algebra F K]

set_option maxHeartbeats 2000000 in
lemma norm_transport (τ : Gal(K/F)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    relNorm F K (ideals τ.toRingEquiv I) = relNorm F K I := by
  let e : 𝓞 K ≃ₐ[𝓞 F] 𝓞 K :=
    { RingOfIntegers.mapRingEquiv τ.toRingEquiv with
      commutes' := by
        intro x
        apply RingOfIntegers.coe_injective
        exact τ.commutes (x : F) }
  change I ∈ MonoidHom.eqLocus ((relNorm F K).comp (ideals τ.toRingEquiv).toMonoidHom) (relNorm F K)
  apply fractionalIdeal_mem_of_prime_factors
  intro p _
  change relNorm F K (ideals τ.toRingEquiv (HeightOneSpectrum.primeIdealUnit K p)) =
    relNorm F K (HeightOneSpectrum.primeIdealUnit K p)
  rw [ideal_prime]
  apply Units.ext
  refine (relNorm_coeIdeal F K _ (primes τ.toRingEquiv p).ne_bot).trans
    (Eq.trans ?_ (relNorm_coeIdeal F K _ p.ne_bot).symm)
  rw [prime_val]
  exact congrArg (fun J : Ideal (𝓞 F) => (J : FractionalIdeal (𝓞 F)⁰ F))
    (Ideal.relNorm_map_algEquiv (R := 𝓞 F) e p.asIdeal)

set_option maxHeartbeats 2000000 in
/-- The conorm image is pointwise fixed, not just invariant as a set. -/
lemma fixed_conorm (τ : Gal(K/F)) (χ : globalRayCharacters F) :
    globalEquiv τ.symm.toRingEquiv (conorm F K χ) = conorm F K χ := by
  apply Subtype.ext
  obtain ⟨m,ψ,hψ⟩ := χ.property
  have h := conorm_at_modulus (L := K) χ m ψ hψ
  rw [global_transport_spec _ _ _ _ h,h]
  apply common
  intro I J he
  let a := DirichletChar.primeToSubgroupInv τ.symm.toRingEquiv (m.induce K) I
  change (ψ.comp (transfer m K)) (RayClassGroup.mk _ a) = _
  rw [conorm_valueAt,conorm_valueAt]
  apply congrArg (fun b : m.coprimeSubgroup => ψ (RayClassGroup.mk m b))
  apply Subtype.ext
  exact (norm_transport τ I.val).trans (congrArg (relNorm F K) he)

variable [Algebra K L] [Algebra F L] [IsScalarTower F K L]

set_option maxHeartbeats 2000000 in
lemma conorm_tower (F K L : Type u) [Field F] [Field K] [Field L]
    [NumberField F] [NumberField K] [NumberField L] [Algebra F K] [Algebra K L]
    [Algebra F L] [IsScalarTower F K L] (χ : globalRayCharacters F) :
    conorm F L χ = conorm K L (conorm F K χ) := by
  apply Subtype.ext
  obtain ⟨m,ψ,hψ⟩ := χ.property
  rw [conorm_at_modulus (L := L) χ m ψ hψ,conorm_at_modulus (L := L) (conorm F K χ)
    (m.induce K) (ψ.comp (transfer m K)) (conorm_at_modulus χ m ψ hψ).symm]
  apply common
  intro I J he
  rw [conorm_valueAt,conorm_valueAt,conorm_valueAt]
  apply congrArg (fun b : m.coprimeSubgroup => ψ (RayClassGroup.mk m b))
  apply Subtype.ext
  exact (congrArg (relNorm F L) he).trans (relNorm_tower F K L J.val)
variable [IsGalois F K] [IsAbelianGalois K L]

/-- In the cyclic step every element of the kernel of restriction is central. -/
lemma central_kernel
    (h : ∀ (τ : Gal(K/F)) (χ : DirichletCharKernel K L),
      globalEquiv τ.symm.toRingEquiv χ.val = χ.val) :
    (AlgEquiv.restrictNormalHom K : Gal(L/F) →* Gal(K/F)).ker ≤
      Subgroup.center Gal(L/F) := by
  intro g hg
  have he : g.restrictNormal K = 1 := hg
  let g' : Gal(L/K) := { g with
    commutes' := fun x => (g.restrictNormal_commutes K x).symm.trans
      (congrArg (algebraMap K L) (AlgEquiv.ext_iff.mp he x)) }
  exact Subgroup.mem_center_iff.mpr fun σ => centralizes σ h g'

set_option maxHeartbeats 2000000 in
lemma abelian_step [IsCyclic Gal(K/F)] (X : Subgroup (globalRayCharacters F))
    (he : DirichletCharKernel K L = X.map (conorm F K)) : IsAbelianGalois F L := by
  have hf (τ : Gal(K/F)) (χ : DirichletCharKernel K L) :
      globalEquiv τ.symm.toRingEquiv χ.val = χ.val := by
    obtain ⟨x,hx,he'⟩ := Subgroup.mem_map.mp (show χ.val ∈ X.map (conorm F K) by
      rw [← he]; exact χ.property)
    rw [← he']
    exact fixed_conorm τ x
  letI : IsGalois F L := by
    apply galois_of_lifts (K := K)
    intro τ
    apply lift_aut τ
    ext x
    exact ⟨fun ⟨y,hy,hyx⟩ => (show y = x from (hf τ ⟨y,hy⟩).symm.trans hyx) ▸ hy,
      fun hx => ⟨x,hx,hf τ ⟨x,hx⟩⟩⟩
  let r : Gal(L/F) →* Gal(K/F) := AlgEquiv.restrictNormalHom K
  exact { toIsGalois := inferInstance
          toIsMulCommutative := r.isMulCommutative_of_isCyclic_of_ker_le_center (central_kernel hf) }

end NumberField.NFDescent

@[expose] public noncomputable section
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFDescent
open Modulus NFChange NFTransport NFReciprocity IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {K F L M : Type u} [Field K] [Field F] [Field L] [Field M]
  [NumberField K] [NumberField F] [NumberField L] [NumberField M]
set_option maxHeartbeats 2000000 in
/-- A subgroup of the extension characters is realized by a subextension. -/
lemma subfield_exists [Algebra K L] [IsAbelianGalois K L] (X : Subgroup (globalRayCharacters K))
    (hX : Finite X) (h : X ≤ DirichletCharKernel K L) : HasClassFieldFor K X := by
  let i := (globalRayCharacters K).subtype
  let H := extensionRayCharacters K L
  have hi : X.map i ≤ H := by
    rintro _ ⟨χ,hχ,rfl⟩
    exact (kernel χ).mp (h hχ)
  obtain ⟨e,he⟩ := IntermediateField.subextensionCorrespondence (K := K) (L := L)
  let S := (X.map i).subgroupOf H
  let E := e.symm S
  have hE : extensionRayCharacters K E = X.map i := by
    rw [← he]
    change (e (e.symm S)).map H.subtype = _
    rw [e.apply_symm_apply]
    ext y
    exact ⟨fun ⟨z,hz,hzy⟩ => hzy ▸ (show H.subtype z ∈ X.map i from hz),
      fun hy => ⟨⟨y,hi hy⟩,hy,rfl⟩⟩
  have hK : DirichletCharKernel K E = X := by
    ext χ
    rw [kernel,hE]
    exact ⟨fun ⟨y,hy,hχ⟩ => (show y = χ from Subtype.ext hχ) ▸ hy, fun hχ => ⟨χ,hχ,rfl⟩⟩
  let f : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  letI : NumberField f.fieldRange :=
    NumberField.of_ringEquiv E f.fieldRange f.equivFieldRange.toRingEquiv
  letI : IsAbelianGalois K f.fieldRange :=
    IsAbelianGalois.of_algHom f.equivFieldRange.symm.toAlgHom
  exact ⟨f.fieldRange,inferInstance,hX,inferInstance,inferInstance,
    (equiv_kernel f.equivFieldRange).symm.trans hK⟩

set_option maxHeartbeats 2000000 in
lemma descend_cyclic [Algebra F K] [IsAbelianGalois F K] [IsCyclic Gal(K/F)]
    (X : Subgroup (globalRayCharacters F)) (hX : Finite X)
    (h : HasClassFieldFor K (X.map (conorm F K))) : HasClassFieldFor F X := by
  obtain ⟨E,nE,_,dE,gE,he⟩ := h
  letI : Algebra F E := ((algebraMap K E).comp (algebraMap F K)).toAlgebra
  letI : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsAbelianGalois F E := abelian_step X he
  apply subfield_exists (L := E) X hX
  intro x hx
  have hx' : conorm F K x ∈ DirichletCharKernel K E := he.symm ▸ Subgroup.mem_map_of_mem _ hx
  change conorm F E x = 1
  rw [conorm_tower F K E]
  exact hx'
open _root_.IntermediateField
lemma finite_map {A B : Type u} [Group A] [Group B] (f : A →* B)
    (X : Subgroup A) (hX : Finite X) : Finite (X.map f) := by
  let g : X → X.map f := fun x => ⟨f x,Subgroup.mem_map_of_mem f x.property⟩
  apply Finite.of_surjective g
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Descend through cyclic subextensions. The fixed field of any
nonidentity automorphism has strictly smaller degree over the base. -/
lemma descend (F K : Type u) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [IsAbelianGalois F K] (X : Subgroup (globalRayCharacters F))
    (hX : Finite X) (h : HasClassFieldFor K (X.map (conorm F K))) : HasClassFieldFor F X := by
  classical
  by_cases hc : IsCyclic Gal(K/F)
  · exact descend_cyclic X hX h
  haveI : Nontrivial Gal(K/F) := not_subsingleton_iff_nontrivial.mp fun h => hc inferInstance
  obtain ⟨σ,hσ⟩ := exists_ne (1 : Gal(K/F))
  let H := Subgroup.zpowers σ
  let E := fixedField H
  let e : H ≃* Gal(K/E) := subgroupEquivAlgEquiv H
  letI : IsCyclic Gal(K/E) := isCyclic_of_surjective e e.surjective
  have hd : Module.finrank F E < Module.finrank F K := by
    have hdeg : 1 < Module.finrank E K := by
      change 1 < Module.finrank (fixedField (Subgroup.zpowers σ)) K
      rw [finrank_fixedField_eq_card,Nat.card_zpowers]
      have hpos := orderOf_pos σ
      have hne := mt orderOf_eq_one_iff.mp hσ
      omega
    calc
      _ = Module.finrank F E * 1 := (mul_one _).symm
      _ < Module.finrank F E * Module.finrank E K := Nat.mul_lt_mul_of_pos_left hdeg
        (Module.finrank_pos)
      _ = _ := Module.finrank_mul_finrank F E K
  have h' : HasClassFieldFor K ((X.map (conorm F E)).map (conorm E K)) := by
    rw [Subgroup.map_map,show (conorm E K).comp (conorm F E) = conorm F K from
      MonoidHom.ext fun χ => (conorm_tower F E K χ).symm]
    exact h
  exact descend F E X hX (descend_cyclic _ (finite_map _ _ hX) h')
termination_by Module.finrank F K
decreasing_by exact hd
lemma level_mono {m n : Modulus K} (h : m ≤ n) :
    levelRayCharacters m ≤ levelRayCharacters n := by
  rintro _ ⟨χ,rfl⟩
  exact ⟨_,NFCharacter.pullback_transition h χ⟩

set_option maxHeartbeats 2000000 in
/-- Real conorm with the domain identified by a character equivalence.
Index both ray levels so that they cover the entire target as well. -/
def system {H : Type u} [CommGroup H] (r : H ≃* globalRayCharacters K)
    (L : Type u) [Field L] [NumberField L] [Algebra K L] :
    ConormSystem K L H (globalRayCharacters L) (Modulus K × Modulus L) where
  levelK i := i.1
  levelL i := i.1.induce L ⊔ i.2
  levelHK i := (levelRayCharacters i.1).comap ((globalRayCharacters K).subtype.comp r.toMonoidHom)
  levelHL i := (levelRayCharacters (i.1.induce L ⊔ i.2)).comap (globalRayCharacters L).subtype
  levelHK_mono := fun _ _ h => Subgroup.comap_mono (level_mono h.1)
  levelHL_mono := fun _ _ h =>
    Subgroup.comap_mono (level_mono (sup_le_sup (NFCharacter.induce_le_of_le h.1) h.2))
  conorm := (conorm K L).comp r.toMonoidHom
  conorm_mem_levelHL := by
    rintro i x ⟨ψ,hψ⟩
    apply level_mono (show i.1.induce L ≤ i.1.induce L ⊔ i.2 from le_sup_left)
    exact ⟨_,(conorm_at_modulus (L := L) (r x) i.1 ψ hψ).symm⟩
  levelHK_top := by
    intro x _
    obtain ⟨m,h⟩ := (r x).property
    exact Subgroup.mem_iSup_of_mem (m,1) h
  levelHL_top := by
    intro y _
    obtain ⟨m,h⟩ := y.property
    exact Subgroup.mem_iSup_of_mem (1,m) (level_mono le_sup_right h)

set_option maxHeartbeats 2000000 in
lemma abstract_of_actual {H : Type u} [CommGroup H] (r : H ≃* globalRayCharacters K)
    (X : Subgroup H) (h : HasClassFieldFor K (X.map r.toMonoidHom)) :
    HasClassField K H X := by
  obtain ⟨L,nL,_,dL,gL,he⟩ := h
  refine ⟨L,inferInstance,nL,inferInstance,dL,gL,globalRayCharacters L,inferInstance,
    Modulus K × Modulus L,inferInstance,inferInstance,system r L,?_⟩
  ext x
  change r x ∈ DirichletCharKernel K L ↔ x ∈ X
  rw [he]
  exact ⟨fun ⟨y,hy,hxy⟩ => r.injective hxy ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

end NumberField.NFDescent
