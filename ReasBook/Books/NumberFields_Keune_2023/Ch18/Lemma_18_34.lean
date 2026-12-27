/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Definition_18_33
public import NumberFields_Keune_2023.Ch18.Lemma_18_34_CharacterIdempotentOrthogonal

/-! # Lemma 18.19 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

theorem characterIdempotent_orthogonal_iff (G : Type u) [Group G] [Fintype G]
    [IsMulCommutative G] :
    OrthogonalIdempotents (fun χ : G →* ℂˣ ↦ characterIdempotent χ)
      ↔ ∀ χ η : G →* ℂˣ,
          characterIdempotent χ * characterIdempotent η
            = if χ = η then characterIdempotent χ else 0 := by
  classical
  rw [OrthogonalIdempotents.iff_mul_eq]

open Classical in

theorem characterIdempotent_orthogonal (G : Type u) [Group G] [Fintype G] [IsMulCommutative G] :
    OrthogonalIdempotents (fun χ : G →* ℂˣ ↦ characterIdempotent χ) := by
  classical
  rw [characterIdempotent_orthogonal_iff]
  intro χ η
  exact characterIdempotent_mul_eq χ η

theorem localizedCharacterIdempotents_orthogonal {G : Type*} [Group G] [Fintype G]
    [IsMulCommutative G] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Nat.card G)) :
    OrthogonalIdempotents (fun χ : G →* ℂˣ ↦ localizedCharacterIdempotent hζ χ) := by
  classical
  let C := cyclotomicCoefficientRing (Nat.card G) ζ
  let f : MonoidAlgebra C G →+* MonoidAlgebra ℂ G :=
    MonoidAlgebra.mapRingHom G C.subtype
  have hf : Function.Injective f := by
    intro x y h
    apply MonoidAlgebra.ext
    try apply Finsupp.ext
    intro g
    apply Subtype.val_injective
    have hg := congrArg (fun z : MonoidAlgebra ℂ G => z.coeff g) h
    simpa [f, MonoidAlgebra.coeff_mapRingHom] using hg
  have hmap (χ : G →* ℂˣ) :
      f (localizedCharacterIdempotent hζ χ) = characterIdempotent χ := by
    exact (exists_localizedCharacterIdempotent hζ χ).choose_spec
  rw [OrthogonalIdempotents.iff_mul_eq]
  intro χ η
  apply hf
  rw [map_mul, hmap, hmap, characterIdempotent_mul_eq]
  by_cases he : χ = η
  · simp [he, hmap]
  · simp [he]

end NumberField
