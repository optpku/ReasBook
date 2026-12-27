/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_63
public import NumberFields_Keune_2023.Ch20.Remark_20_51_RayClassSystem

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField.Modulus

variable {K : Type u} [Field K] [NumberField K]

/-- Inducing a modulus preserves the divisibility ordering. -/
theorem induce_mono (L : Type u) [Field L] [NumberField L] [Algebra K L] :
    Monotone (fun m : Modulus K ↦ m.induce L) := by
  intro m n h
  have hm := (le_def m n).mp h
  refine (le_def (m.induce L) (n.induce L)).mpr ⟨?_, ?_⟩
  · rcases hm.1 with ⟨I, hI⟩
    refine ⟨I.map (algebraMap (𝓞 K) (𝓞 L)), ?_⟩
    rw [induce_finitePart, induce_finitePart, hI, Ideal.map_mul]
  · intro w hw
    obtain ⟨v, hv, hAbove⟩ := (mem_induce_infinitePart m L).mp hw
    exact (mem_induce_infinitePart n L).mpr ⟨v, hm.2 hv, hAbove⟩

/-- The relative norm commutes with transition maps between ray class groups. -/
theorem transfer_transition_apply (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] {m n : Modulus K} (h : m ≤ n)
    (x : (n.induce L).RayClassGroup) :
    transfer m L (RayClassGroup.transition (induce_mono L h) x) =
      RayClassGroup.transition h (transfer n L x) := by
  obtain ⟨I, rfl⟩ := RayClassGroup.mk_surjective (n.induce L) x
  simp only [RayClassGroup.transition_mk, transfer_mk]
  rfl

/-- The relative norm on compatible families of ray classes. Its coordinate at
`m` is the transfer of the coordinate at `m.induce L`. -/
def rayClassLimit.norm (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] : rayClassLimit L →* rayClassLimit K where
  toFun x := ⟨fun m ↦ transfer m L (rayClassLimit.proj (m.induce L) x), by
    apply (rayClassLimit.mem_iff _).mpr
    intro m n h
    rw [← transfer_transition_apply L h,
      rayClassLimit.proj_compat (induce_mono L h) x]⟩
  map_one' := by
    apply Subtype.ext
    funext m
    change transfer m L (rayClassLimit.proj (m.induce L) 1) = 1
    simp only [map_one]
  map_mul' x y := by
    apply Subtype.ext
    funext m
    change transfer m L (rayClassLimit.proj (m.induce L) (x * y)) =
      transfer m L (rayClassLimit.proj (m.induce L) x) *
        transfer m L (rayClassLimit.proj (m.induce L) y)
    simp only [map_mul]

/-- Projecting the norm to a modulus gives the corresponding levelwise transfer. -/
theorem rayClassLimit.proj_norm {L : Type u} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (m : Modulus K) (x : rayClassLimit L) :
    rayClassLimit.proj m (rayClassLimit.norm K L x) =
      transfer m L (rayClassLimit.proj (m.induce L) x) :=
  rfl

/-- Pullback along the limit norm sends a levelwise character to the pullback
of its composite with the corresponding transfer. -/
theorem rayCharacterPullback_comp_norm {L : Type u} [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (m : Modulus K) (χ : DirichletChar K m) :
    (rayCharacterPullback m χ).comp (rayClassLimit.norm K L) =
      rayCharacterPullback (m.induce L) (χ.comp (transfer m L)) := by
  apply MonoidHom.ext
  intro x
  rfl

end NumberField.Modulus

namespace NumberField

open Modulus

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The modulus-free conorm `ν_L^K` on finite-level characters, given by
precomposition with the relative norm of compatible ray classes. -/
def conorm (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] : globalRayCharacters K →* globalRayCharacters L where
  toFun χ := ⟨χ.1.comp (rayClassLimit.norm K L), by
    obtain ⟨m, ψ, hψ⟩ := χ.2
    exact ⟨m.induce L, ψ.comp (transfer m L),
      (rayCharacterPullback_comp_norm m ψ).symm.trans
        (congrArg (fun φ ↦ φ.comp (rayClassLimit.norm K L)) hψ)⟩⟩
  map_one' := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    rfl
  map_mul' χ ψ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    rfl

/-- The underlying character of the conorm is the character evaluated on the
norm of a compatible ray class family. -/
theorem conorm_apply (χ : globalRayCharacters K) (x : rayClassLimit L) :
    (conorm K L χ).1 x = χ.1 (rayClassLimit.norm K L x) :=
  rfl

/-- A finite-level representative of a conorm is the original representative
composed with the norm transfer at that modulus. -/
theorem conorm_at_modulus (χ : globalRayCharacters K) (m : Modulus K)
    (ψ : DirichletChar K m) (hψ : rayCharacterPullback m ψ = χ.1) :
    (conorm K L χ).1 = rayCharacterPullback (m.induce L) (ψ.comp (transfer m L)) := by
  change χ.1.comp (rayClassLimit.norm K L) = _
  rw [← hψ, rayCharacterPullback_comp_norm]

/-- At an ideal relatively prime to the induced modulus, the representative
of the conorm takes the value of the original character on its ideal norm. -/
theorem conorm_valueAt (m : Modulus K) (ψ : DirichletChar K m)
    (I : (m.induce L).coprimeSubgroup) :
    (ψ.comp (transfer m L)) (RayClassGroup.mk (m.induce L) I) =
      ψ (RayClassGroup.mk m (normHom m L I)) := by
  change ψ (transfer m L (RayClassGroup.mk (m.induce L) I)) = _
  rw [transfer_mk]

end NumberField
