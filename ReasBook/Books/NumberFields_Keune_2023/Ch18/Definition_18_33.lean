/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import NumberFields_Keune_2023.Ch18.Definition_18_40_CharacterIdempotent

@[expose] public section

namespace NumberField

def cyclotomicCoefficientRing (n : ℕ) (ζ : ℂ) : Subring ℂ :=
  Subring.closure ({(n : ℂ)⁻¹, ζ} : Set ℂ)

theorem exists_localizedCharacterIdempotent {G : Type*} [Group G] [Fintype G]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Nat.card G)) (χ : G →* ℂˣ) :
    ∃ ε : MonoidAlgebra (cyclotomicCoefficientRing (Nat.card G) ζ) G,
      MonoidAlgebra.mapRingHom G (cyclotomicCoefficientRing (Nat.card G) ζ).subtype ε =
        characterIdempotent χ := by
  classical
  let C := cyclotomicCoefficientRing (Nat.card G) ζ
  have ha : (Nat.card G : ℂ)⁻¹ ∈ C := by
    unfold C cyclotomicCoefficientRing
    apply Subring.subset_closure
    simp
  have hz : ζ ∈ C := by
    unfold C cyclotomicCoefficientRing
    apply Subring.subset_closure
    simp
  have hb (g : G) : (χ g : ℂ) ∈ C := by
    have hpow : (χ g : ℂ) ^ Nat.card G = 1 := by
      have hu : χ g ^ Nat.card G = 1 := by
        rw [← map_pow, pow_card_eq_one', map_one]
      simpa using congrArg (fun u : ℂˣ => (u : ℂ)) hu
    have hp : 0 < Nat.card G := Nat.card_pos
    letI : NeZero (Nat.card G) := ⟨hp.ne'⟩
    obtain ⟨i, hi⟩ := hζ.eq_pow_of_pow_eq_one hpow
    have hm := C.pow_mem hz i
    grind only
  let a : C := ⟨(Nat.card G : ℂ)⁻¹, ha⟩
  let b (g : G) : C := ⟨(χ g : ℂ), hb g⟩
  refine ⟨∑ g : G, MonoidAlgebra.single g⁻¹ (a * b g), ?_⟩
  unfold characterIdempotent
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro g _
  apply MonoidAlgebra.ext
  try apply Finsupp.ext
  intro x
  rw [MonoidAlgebra.coeff_mapRingHom]
  change C.subtype (Finsupp.single g⁻¹ (a * b g) x) =
    (Nat.card G : ℂ)⁻¹ * Finsupp.single g⁻¹ (χ g : ℂ) x
  simp only [Finsupp.single_apply]
  split
  · rfl
  · simp

noncomputable def localizedCharacterIdempotent {G : Type*} [Group G] [Fintype G]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Nat.card G)) (χ : G →* ℂˣ) :
    MonoidAlgebra (cyclotomicCoefficientRing (Nat.card G) ζ) G :=
  (exists_localizedCharacterIdempotent hζ χ).choose

end NumberField
