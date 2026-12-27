/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_28_ArtinClassGroup
public import NumberFields_Keune_2023.Ch13.Proposition_13_63
public import NumberFields_Keune_2023.Ch20.Remark_20_51_RayClassSystem

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

namespace NumberField.Modulus

universe u

variable {K : Type u} [Field K] [NumberField K]

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

private theorem induce_le_of_le {m n : Modulus K} (h : m ≤ n) :
    m.induce L ≤ n.induce L := by
  constructor
  · rw [induce_finitePart, induce_finitePart, Ideal.dvd_iff_le]
    exact Ideal.map_mono (Ideal.dvd_iff_le.mp h.1)
  · intro w hw
    obtain ⟨v,hv,hvw⟩ := (mem_induce_infinitePart _ _).mp hw
    exact (mem_induce_infinitePart _ _).mpr ⟨v,h.2 hv,hvw⟩

private theorem pullback_transition {m n : Modulus K} (h : m ≤ n) (ψ : DirichletChar K m) :
    rayCharacterPullback n (ψ.comp (RayClassGroup.transition h)) = rayCharacterPullback m ψ := by
  apply MonoidHom.ext
  intro x
  change ψ (RayClassGroup.transition h (x.val n)) = ψ (x.val m)
  exact congrArg ψ (x.property h)

private theorem normTrivial_transition {m n : Modulus K} (h : m ≤ n) (ψ : DirichletChar K m)
    (hψ : ∀ I : (m.induce L).coprimeSubgroup, ψ (RayClassGroup.mk m (m.normHom L I)) = 1) :
    ∀ I : (n.induce L).coprimeSubgroup,
      (ψ.comp (RayClassGroup.transition h)) (RayClassGroup.mk n (n.normHom L I)) = 1 := by
  intro I
  let J : (m.induce L).coprimeSubgroup :=
    ⟨I.val, coprimeSubgroup_le (induce_le_of_le (L := L) h) I.property⟩
  have he : RayClassGroup.transition h (RayClassGroup.mk n (n.normHom L I)) =
      RayClassGroup.mk m (m.normHom L J) := rfl
  change ψ (RayClassGroup.transition h (RayClassGroup.mk n (n.normHom L I))) = 1
  rw [he]
  exact hψ J

def extensionRayCharacters (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] : Subgroup (rayClassLimit K →* ℂˣ) where
  carrier := {χ | ∃ (m : Modulus K) (ψ : DirichletChar K m),
    rayCharacterPullback m ψ = χ ∧
      ∀ I : (m.induce L).coprimeSubgroup, ψ (RayClassGroup.mk m (m.normHom L I)) = 1}
  one_mem' := by
    exact ⟨Modulus.one K, 1, map_one _, fun I => rfl⟩
  mul_mem' := by
    rintro χ ξ ⟨m,ψ,hm,hψ⟩ ⟨n,η,hn,hη⟩
    let a := m ⊔ n
    let hma : m ≤ a := le_sup_left
    let hna : n ≤ a := le_sup_right
    refine ⟨a, ψ.comp (RayClassGroup.transition hma) * η.comp (RayClassGroup.transition hna), ?_, ?_⟩
    · rw [map_mul, pullback_transition hma, pullback_transition hna, hm, hn]
    · intro I
      change (ψ.comp (RayClassGroup.transition hma)) (RayClassGroup.mk a (a.normHom L I)) *
        (η.comp (RayClassGroup.transition hna)) (RayClassGroup.mk a (a.normHom L I)) = 1
      rw [normTrivial_transition hma ψ hψ, normTrivial_transition hna η hη, mul_one]
  inv_mem' := by
    rintro χ ⟨m,ψ,hm,hψ⟩
    refine ⟨m, ψ⁻¹, ?_, ?_⟩
    · apply MonoidHom.ext
      intro x
      change (ψ (x.val m))⁻¹ = (χ x)⁻¹
      exact congrArg (fun u : ℂˣ => u⁻¹) (congrArg (fun f => f x) hm)
    · intro I
      change (ψ (RayClassGroup.mk m (m.normHom L I)))⁻¹ = 1
      rw [hψ, inv_one]

end NumberField.Modulus
