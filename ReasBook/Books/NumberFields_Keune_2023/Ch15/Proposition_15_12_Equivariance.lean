/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_12_Transport

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFDescent
open Modulus NFChange NFTransport NFReciprocity IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {K F L M : Type u} [Field K] [Field F] [Field L] [Field M]
  [NumberField K] [NumberField F] [NumberField L] [NumberField M]

variable [Algebra K L] [IsAbelianGalois K L]

lemma full_level (m : Modulus K) (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (hφ : m.IsArtinMapFor L φ) : m.IsArtinMapFor L (full K L) := by
  apply full_artin m hφ.1.1
  intro I hi
  exact (agree m φ hφ ⟨I,NFRay.ray_coprime m hi⟩).trans (hφ.1.2 hi)

-- Comparing dual characters unfolds two different modulus levels.
set_option maxHeartbeats 2000000 in
lemma dual_eq (m n : Modulus K) (hm : m.IsArtinMapFor L (full K L))
    (hn : n.IsArtinMapFor L (full K L)) (ξ : Gal(L/K) →* ℂˣ) :
    (dual m hm ξ).val = (dual n hn ξ).val := by
  apply Subtype.ext
  rw [dual_eval, dual_eval]
  exact (NFCharacter.stable (show m ≤ m ⊔ n from le_sup_left) hm ξ).symm.trans
    (NFCharacter.stable (show n ≤ m ⊔ n from le_sup_right) hn ξ)

-- Rewriting the pullback compares dual maps over transported levels.
set_option maxHeartbeats 2000000 in
/-- The transpose of conjugation is the pullback on global characters.
The modulus need not be fixed by the automorphism. -/
lemma pullback (e : K ≃+* K) (σ : L ≃+* L)
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (e x))
    (m : Modulus K) (h : m.IsArtinMapFor L (full K L)) (ξ : Gal(L/K) →* ℂˣ) :
    globalEquiv e.symm (dual m h ξ).val =
      (dual m h (ξ.comp (conjugate e σ hs).toMonoidHom)).val := by
  rw [dual_eq m _ h (to_level e σ hs m h) ξ]
  exact dual_commute e σ hs m h ξ

variable {HK HL : Type u} [Group HK] [Group HL]
  {ι : Type u} [Preorder ι] [IsDirectedOrder ι]

set_option maxHeartbeats 2000000 in
lemma realized (m : Modulus K) (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (hφ : m.IsArtinMapFor L φ) (S : ConormSystem K L HK HL ι)
    (ρ : S.HLK ≃* m.artinCharacters L φ) (e : (Gal(L/K) →* ℂˣ) ≃* S.HLK)
    (he : m.IsDualArtinIso L φ S ρ e)
    (r : HK ≃* globalRayCharacters K)
    (hr : ∀ y : S.HLK, (r y).val = rayCharacterPullback m (ρ y).val)
    (ξ : Gal(L/K) →* ℂˣ) : r (e ξ) = (dual m (full_level m φ hφ) ξ).val := by
  apply Subtype.ext
  rw [hr,dual_eval]
  apply congrArg (rayCharacterPullback m)
  apply MonoidHom.ext
  intro z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
  exact (he ξ a).trans (congrArg ξ (agree m φ hφ a).symm)

variable [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsGalois F K]

lemma conj_eq (B : ConjugationAction F K L) (τ : Gal(K/F)) (σ : Gal(L/F))
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (τ x)) :
    B.conj τ = conjugate τ.toRingEquiv σ.toRingEquiv hs :=
  MulEquiv.ext fun g => AlgEquiv.ext (B.conj_spec τ σ hs g)

/-- The abstract left action must realize transport of ray characters.
The pullback by τ is therefore the action at τ⁻¹. -/
def Represents (S : ConormSystem K L HK HL ι) (A : StarAction F K L HK HL ι S)
    (r : HK ≃* globalRayCharacters K) : Prop :=
  S.HLK.map r.toMonoidHom = DirichletCharKernel K L ∧
    ∀ (τ : Gal(K/F)) (x : HK), r (A.star τ x) = globalEquiv τ.toRingEquiv (r x)

set_option maxHeartbeats 2000000 in
lemma stable_kernel (S : ConormSystem K L HK HL ι) (A : StarAction F K L HK HL ι S)
    (r : HK ≃* globalRayCharacters K) (hr : Represents S A r) (h : A.IsInvariant S.HLK)
    (τ : Gal(K/F)) :
    (DirichletCharKernel K L).map (globalEquiv τ.symm.toRingEquiv).toMonoidHom =
      DirichletCharKernel K L := by
  rw [← hr.1, Subgroup.map_map]
  have he : (globalEquiv τ.symm.toRingEquiv).toMonoidHom.comp r.toMonoidHom =
      r.toMonoidHom.comp (A.star τ.symm).toMonoidHom := MonoidHom.ext fun x => (hr.2 τ.symm x).symm
  rw [he,← Subgroup.map_map,h τ.symm]

set_option maxHeartbeats 2000000 in
/-- The dual group separates points, so pointwise triviality on the kernel
implies that every prolongation centralizes the relative Galois group. -/
lemma centralizes (σ : Gal(L/F))
    (h : ∀ (τ : Gal(K/F)) (χ : DirichletCharKernel K L),
      globalEquiv τ.symm.toRingEquiv χ.val = χ.val)
    (g : Gal(L/K)) : σ * g.restrictScalars F = g.restrictScalars F * σ := by
  let τ := σ.restrictNormal K
  have hs (x : K) : σ (algebraMap K L x) = algebraMap K L (τ x) :=
    (σ.restrictNormal_commutes K x).symm
  let c := conjugate τ.toRingEquiv σ.toRingEquiv hs
  obtain ⟨m,hm⟩ := NFCharacter.level K L
  have hc : c g = g := by
    apply (CommGroup.forall_apply_eq_apply_iff _ (M := ℂ)).mp
    intro ξ
    have he : ξ.comp c.toMonoidHom = ξ := (dual m hm).injective (Subtype.ext
      ((pullback τ.toRingEquiv σ.toRingEquiv hs m hm ξ).symm.trans (h τ (dual m hm ξ))))
    exact DFunLike.congr_fun he g
  apply AlgEquiv.ext
  intro x
  have he := DFunLike.congr_fun hc (σ x)
  change σ (g (σ.symm (σ x))) = g (σ x) at he
  rw [σ.symm_apply_apply] at he
  exact he

end NumberField.NFDescent
