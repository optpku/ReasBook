/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11_Global

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFTransport
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F]

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]

set_option maxHeartbeats 2000000 in
lemma trivial (χ : globalRayCharacters K) (m : Modulus K) (ψ : DirichletChar K m)
    (hψ : rayCharacterPullback m ψ = χ.val) :
    χ ∈ DirichletCharKernel K L ↔
      ∀ I : (m.induce L).coprimeSubgroup, ψ (RayClassGroup.mk m (m.normHom L I)) = 1 := by
  change conorm K L χ = 1 ↔ _
  rw [← Subtype.val_inj,conorm_at_modulus (L := L) χ m ψ hψ]
  change rayCharacterPullback _ _ = 1 ↔ _
  rw [← map_one (rayCharacterPullback (m.induce L)),(rayCharacterPullback_injective _).eq_iff]
  constructor
  · intro he I
    exact (conorm_valueAt m ψ I).symm.trans (DFunLike.congr_fun he (RayClassGroup.mk _ I))
  · intro h
    apply MonoidHom.ext
    intro z
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
    exact (conorm_valueAt m ψ a).trans (h a)

lemma kernel (χ : globalRayCharacters K) :
    χ ∈ DirichletCharKernel K L ↔ χ.val ∈ extensionRayCharacters K L := by
  constructor
  · intro h
    obtain ⟨m,ψ,hψ⟩ := χ.property
    exact ⟨m,ψ,hψ,(trivial χ m ψ hψ).mp h⟩
  · rintro ⟨m,ψ,hψ,h⟩
    exact (trivial χ m ψ hψ).mpr h

set_option maxHeartbeats 2000000 in
def dual (m : Modulus K) (h : m.IsArtinMapFor L (full K L)) :
    (Gal(L/K) →* ℂˣ) ≃* DirichletCharKernel K L := by
  let f : (Gal(L/K) →* ℂˣ) →* globalRayCharacters K :=
    (NFCharacter.embed m h).codRestrict _ (fun χ =>
      ⟨m,(m.dualArtin L (full K L) h.1 χ).val,rfl⟩)
  let g := f.codRestrict (DirichletCharKernel K L) (fun χ => (kernel _).mpr
    ((NFCharacter.range_eq m h).symm ▸ (show (f χ).val ∈ (NFCharacter.embed m h).range from ⟨χ,rfl⟩)))
  apply MulEquiv.ofBijective g
  constructor
  · intro χ ψ he
    exact NFCharacter.injective m h (congrArg (fun x : DirichletCharKernel K L => x.val.val) he)
  · intro χ
    have ht := (kernel χ.val).mp χ.property
    rw [NFCharacter.range_eq m h] at ht
    obtain ⟨ψ,hψ⟩ := ht
    exact ⟨ψ,Subtype.ext (Subtype.ext hψ)⟩

lemma dual_eval (m : Modulus K) (h : m.IsArtinMapFor L (full K L)) (χ : Gal(L/K) →* ℂˣ) :
    (dual m h χ).val.val = NFCharacter.embed m h χ := rfl
end NumberField.NFTransport
