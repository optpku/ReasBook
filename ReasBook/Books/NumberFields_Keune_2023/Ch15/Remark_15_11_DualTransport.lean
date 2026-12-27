/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11_Squares
public import NumberFields_Keune_2023.Ch15.Remark_15_11_Kernel

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFTransport
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F]

variable {L M : Type u} [Field L] [Field M] [NumberField L] [NumberField M]
  [Algebra K L] [Algebra F M] [FiniteDimensional K L] [FiniteDimensional F M]
  [IsAbelianGalois K L] [IsAbelianGalois F M]

lemma dual_spec (m : Modulus K) (h : m.IsArtinMapFor L (full K L))
    (a : m.artinClassGroup L ≃* Gal(L/K)) (ha : m.IsArtinClassIso L (full K L) a)
    (χ : Gal(L/K) →* ℂˣ) : ∃ ψ : DirichletChar K m,
      rayCharacterPullback m ψ = (dual m h χ).val.val ∧
      ∀ b : m.coprimeSubgroup, ψ (RayClassGroup.mk m b) = χ (a (artinClassGroup.mk m L b)) := by
  refine ⟨(m.dualArtin L (full K L) h.1 χ).val,rfl,fun b => ?_⟩
  rw [ha b]
  rfl

set_option maxHeartbeats 2000000 in
lemma dual_commute (e : K ≃+* F) (σ : L ≃+* M)
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap F M (e x))
    (m : Modulus K) (h : m.IsArtinMapFor L (full K L))
    (χ : Gal(M/F) →* ℂˣ) :
    globalEquiv e.symm (dual _ (to_level e σ hs m h) χ).val =
      (dual m h (χ.comp (conjugate e σ hs).toMonoidHom)).val := by
  let n := m.mapEquiv e
  let c := conjugate e σ hs
  let h' := to_level e σ hs m h
  let ψ := (n.dualArtin M (full F M) h'.1 χ).val
  let ξ := (m.dualArtin L (full K L) h.1 (χ.comp c.toMonoidHom)).val
  apply Subtype.ext
  change (rayCharacterPullback n ψ).comp (limit e.symm) = rayCharacterPullback m ξ
  rw [level_apply]
  apply same (Modulus.back e m)
  intro I J hij
  change χ (full F M (ideals e I.val)) = χ (c (full K L J.val))
  rw [hij,← artin e σ hs m h.1.1 J]
end NumberField.NFTransport
