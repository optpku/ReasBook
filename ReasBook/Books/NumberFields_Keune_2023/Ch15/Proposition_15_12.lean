/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_12_Equivariance
public import NumberFields_Keune_2023.Ch15.Remark_15_11
public import NumberFields_Keune_2023.Ch13.Definition_13_54
public import NumberFields_Keune_2023.Ch13.Definition_13_67
public import NumberFields_Keune_2023.Ch14.Proposition_14_28_ArtinClassGroup
public import NumberFields_Keune_2023.Ch15.Proposition_15_12_GaloisAction
public import NumberFields_Keune_2023.Ch16.Remark_16_107_Characters
public import NumberFields_Keune_2023.Ch19.Example_19_69_Conorm
public import Mathlib.RingTheory.FractionalIdeal.Basic

/-! # Proposition 15.6 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

open Modulus NFDescent NFChange NFTransport
set_option backward.isDefEq.respectTransparency false

variable {K₀ K L : Type u} [Field K₀] [Field K] [Field L]
variable [NumberField K₀] [NumberField K] [NumberField L]
variable [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [IsScalarTower K₀ K L]
variable [FiniteDimensional K₀ K] [IsGalois K₀ K] [FiniteDimensional K L] [IsAbelianGalois K L]
variable {HK HL : Type u} [Group HK] [Group HL]
variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι]

set_option maxHeartbeats 2600000 in
theorem isGalois_iff_dirichletCharKernel_invariant
    {K₀ K L : Type u} [Field K₀] [Field K] [Field L]
    [NumberField K₀] [NumberField K] [NumberField L]
    [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [IsScalarTower K₀ K L]
    [FiniteDimensional K L] [IsGalois K₀ K] [IsAbelianGalois K L] :
    IsGalois K₀ L ↔ ∀ τ : Gal(K/K₀), ∀ t : Modulus.globalRayCharacters K ≃*
        Modulus.globalRayCharacters K,
      IsGlobalRayTransport τ.symm.toRingEquiv t →
      (DirichletCharKernel K L).map t.toMonoidHom = DirichletCharKernel K L := by
  constructor
  · intro h τ t ht
    obtain ⟨σ,hσ⟩ := prolong (L := L) τ
    rw [NFDescent.unique _ t ht]
    exact transport τ.toRingEquiv σ.toRingEquiv hσ
  · intro h
    apply galois_of_lifts (K := K)
    exact fun τ => lift_aut τ (h τ _ (global_transport_spec _))

theorem isInvariant_of_isGalois (S : ConormSystem K L HK HL ι) (A : StarAction K₀ K L HK HL ι S)
    (h : IsGalois K₀ L) : A.IsInvariant S.HLK := by
  intro τ
  obtain ⟨σ,hσ⟩ := prolong (L := L) τ
  exact A.map_hlk_eq τ σ hσ

theorem isGalois_of_isInvariant (S : ConormSystem K L HK HL ι) (A : StarAction K₀ K L HK HL ι S)
    (r : HK ≃* globalRayCharacters K) (hr : Represents S A r)
    (h : A.IsInvariant S.HLK) : IsGalois K₀ L := by
  apply galois_of_lifts (K := K)
  exact fun τ => lift_aut τ (stable_kernel S A r hr h τ)

theorem isGalois_iff_isInvariant (S : ConormSystem K L HK HL ι)
    (A : StarAction K₀ K L HK HL ι S)
    (r : HK ≃* globalRayCharacters K) (hr : Represents S A r) : IsGalois K₀ L ↔ A.IsInvariant S.HLK :=
  ⟨isInvariant_of_isGalois S A,isGalois_of_isInvariant S A r hr⟩

set_option maxHeartbeats 2600000 in
theorem map_star_dualArtin_eq (S : ConormSystem K L HK HL ι) (A : StarAction K₀ K L HK HL ι S)
    (B : ConjugationAction K₀ K L) (𝔪 : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsArtinMapFor L φ)
    (ρ : S.HLK ≃* 𝔪.artinCharacters L φ) (e : (Gal(L/K) →* ℂˣ) ≃* S.HLK)
    (he : 𝔪.IsDualArtinIso L φ S ρ e)
    (r : HK ≃* globalRayCharacters K) (hr : Represents S A r)
    (hρ : ∀ y : S.HLK, (r y).val = rayCharacterPullback 𝔪 (ρ y).val)
    (h : IsGalois K₀ L) (τ : Gal(K/K₀))
    (ξ : Gal(L/K) →* ℂˣ) :
    A.star τ.symm (e ξ) = e (ξ.comp (B.conj τ).toMonoidHom) := by
  obtain ⟨σ,hσ⟩ := prolong (L := L) τ
  apply r.injective
  rw [hr.2,realized 𝔪 φ hφ S ρ e he r hρ,realized 𝔪 φ hφ S ρ e he r hρ,conj_eq B τ σ hσ]
  exact pullback τ.toRingEquiv σ.toRingEquiv hσ 𝔪 (full_level 𝔪 φ hφ) ξ

set_option maxHeartbeats 2600000 in
theorem map_conj_artinClassGroup_eq (S : ConormSystem K L HK HL ι)
    (A : StarAction K₀ K L HK HL ι S) (B : ConjugationAction K₀ K L) (𝔪 : Modulus K)
    (C : ArtinClassTwisting K₀ K L HK HL ι S A 𝔪)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsArtinMapFor L φ)
    (e𝔪 : 𝔪.artinClassGroup L ≃* Gal(L/K)) (he𝔪 : 𝔪.IsArtinClassIso L φ e𝔪)
    (h : IsGalois K₀ L) (τ : Gal(K/K₀))
    (hc : ∀ a : 𝔪.coprimeSubgroup, ∃ b : 𝔪.coprimeSubgroup,
      b.val = ideals τ.toRingEquiv a.val ∧
      C.star τ (artinClassGroup.mk 𝔪 L a) = artinClassGroup.mk 𝔪 L b)
    (𝔞 : 𝔪.artinClassGroup L) :
    B.conj τ (e𝔪 𝔞) = e𝔪 (C.star τ 𝔞) := by
  obtain ⟨σ,hσ⟩ := prolong (L := L) τ
  obtain ⟨a,rfl⟩ := artinClassGroup.mk_surjective 𝔪 L 𝔞
  obtain ⟨b,hb,hc'⟩ := hc a
  rw [hc',he𝔪 a,he𝔪 b,← agree 𝔪 φ hφ a,← agree 𝔪 φ hφ b,hb,conj_eq B τ σ hσ]
  exact NFTransport.artin τ.toRingEquiv σ.toRingEquiv hσ 𝔪 hφ.1.1 a

set_option maxHeartbeats 2600000 in
theorem star_eq_self_of_conj_eq_one (S : ConormSystem K L HK HL ι)
    (A : StarAction K₀ K L HK HL ι S) (B : ConjugationAction K₀ K L) (𝔪 : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsArtinMapFor L φ)
    (ρ : S.HLK ≃* 𝔪.artinCharacters L φ) (e : (Gal(L/K) →* ℂˣ) ≃* S.HLK)
    (he : 𝔪.IsDualArtinIso L φ S ρ e)
    (r : HK ≃* globalRayCharacters K) (hr : Represents S A r)
    (hρ : ∀ y : S.HLK, (r y).val = rayCharacterPullback 𝔪 (ρ y).val)
    (h : IsGalois K₀ L) (τ : Gal(K/K₀))
    (hτ : B.conj τ = 1) {x : HK} (hx : x ∈ S.HLK) : A.star τ x = x := by
  obtain ⟨ξ,hξ⟩ := e.surjective ⟨x,hx⟩
  have ht := map_star_dualArtin_eq S A B 𝔪 φ hφ ρ e he r hr hρ h τ ξ
  rw [hτ,show ξ.comp (1 : MulAut Gal(L/K)).toMonoidHom = ξ from rfl,hξ] at ht
  change A.star τ.symm x = x at ht
  have hi : A.star τ.symm = (A.star τ)⁻¹ := map_inv A.star τ
  rw [hi] at ht
  exact (congrArg (A.star τ) ht.symm).trans ((A.star τ).apply_symm_apply x)

end NumberField
