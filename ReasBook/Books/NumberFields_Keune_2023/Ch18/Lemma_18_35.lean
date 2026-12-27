/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import NumberFields_Keune_2023.Ch18.Lemma_18_34
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.NumberTheory.MulChar.Duality
public import NumberFields_Keune_2023.Ch18.Definition_18_33
public import NumberFields_Keune_2023.Ch18.Lemma_18_35_CharacterBasis
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Lemma 18.20 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open Module

namespace NumberField

def characterIdempotentBasis (G : Type u) [Group G] [Fintype G] [IsMulCommutative G]
    [Fintype (G →* ℂˣ)] : Basis (G →* ℂˣ) ℂ (MonoidAlgebra ℂ G) :=
  Basis.mk (characterIdempotent_linearIndependent G) (characterIdempotent_span_eq_top G).ge

/-- The basis vector of `NumberField.characterIdempotentBasis` indexed by a character `χ ∈ G^∨` is
the character idempotent `ε_χ`: the bundled basis has underlying family `χ ↦ ε_χ` and not some
other basis of `ℂ[G]`. -/
theorem characterIdempotentBasis_apply (G : Type u) [Group G] [Fintype G] [IsMulCommutative G]
    [Fintype (G →* ℂˣ)] (χ : G →* ℂˣ) :
    characterIdempotentBasis G χ = characterIdempotent χ := by
  classical
  unfold characterIdempotentBasis
  exact Module.Basis.mk_apply _ _ _

theorem characterIdempotentBasis_repr_apply (G : Type u) [Group G] [Fintype G] [IsMulCommutative G]
    [Fintype (G →* ℂˣ)] (α : MonoidAlgebra ℂ G) (χ : G →* ℂˣ) :
    (characterIdempotentBasis G).repr α χ = fourierCoeff α χ := by
  classical
  calc
    (characterIdempotentBasis G).repr α χ =
        (characterIdempotentBasis G).repr
          (∑ η : G →* ℂˣ, fourierCoeff α η • characterIdempotent η) χ :=
      congrArg (fun x => (characterIdempotentBasis G).repr x χ)
        (characterIdempotent_expansion G α)
    _ = fourierCoeff α χ := by
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply,
        ← characterIdempotentBasis_apply G, Module.Basis.repr_self,
        Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single χ]
      · simp
      · intro η _ hη
        simp [Ne.symm hη]
      · simp

theorem localizedCharacterIdempotents_basis {G : Type*} [Group G] [Fintype G]
    [IsMulCommutative G] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Nat.card G)) :
    ∃ b : Module.Basis (G →* ℂˣ) (cyclotomicCoefficientRing (Nat.card G) ζ)
        (MonoidAlgebra (cyclotomicCoefficientRing (Nat.card G) ζ) G),
      ∀ χ : G →* ℂˣ, b χ = localizedCharacterIdempotent hζ χ := by
  classical
  letI : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
  have hc : Nat.card (G →* ℂˣ) = Nat.card G := by
    have h := Nat.card_congr
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv
    exact h
  haveI : Finite (G →* ℂˣ) := by
    have hp : 0 < Nat.card (G →* ℂˣ) := by rw [hc]; exact Nat.card_pos
    exact (Nat.card_pos_iff.mp hp).2
  letI : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  let C := cyclotomicCoefficientRing (Nat.card G) ζ
  let φ : MonoidAlgebra C G →+* MonoidAlgebra ℂ G :=
    MonoidAlgebra.mapRingHom G C.subtype
  let e : (G →* ℂˣ) → MonoidAlgebra C G := localizedCharacterIdempotent hζ
  have hφ (a : MonoidAlgebra C G) (g : G) :
      (φ a).coeff g = (a.coeff g : ℂ) := by
    simp [φ, MonoidAlgebra.coeff_mapRingHom]
  have hinj : Function.Injective φ := by
    intro a b hab
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    apply Subtype.ext
    rw [← hφ, ← hφ, hab]
  have hsm (r : C) (a : MonoidAlgebra C G) :
      φ (r • a) = (r : ℂ) • φ a := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    rw [hφ, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply, hφ]
    rfl
  have he (χ : G →* ℂˣ) : φ (e χ) = characterIdempotent χ := by
    exact (exists_localizedCharacterIdempotent hζ χ).choose_spec
  have hli : LinearIndependent C e := by
    rw [Fintype.linearIndependent_iff]
    intro c h χ
    have hm := congrArg φ h
    simp only [map_sum, hsm, he, map_zero] at hm
    have hz := (Fintype.linearIndependent_iff.mp
      (characterIdempotent_linearIndependent G)) (fun η => (c η : ℂ)) hm χ
    exact Subtype.ext hz
  have hzeta : ζ ∈ C := by
    unfold C cyclotomicCoefficientRing
    apply Subring.subset_closure
    simp
  have hchar (χ : G →* ℂˣ) (g : G) : (χ g : ℂ) ∈ C := by
    have hu : χ g ^ Nat.card G = 1 := by
      rw [← map_pow, pow_card_eq_one', map_one]
    have hp : (χ g : ℂ) ^ Nat.card G = 1 := by
      simpa using congrArg (fun u : ℂˣ => (u : ℂ)) hu
    obtain ⟨i, hi⟩ := hζ.eq_pow_of_pow_eq_one hp
    rw [← hi.2]
    exact C.pow_mem hzeta i
  have hsp : ⊤ ≤ Submodule.span C (Set.range e) := by
    intro a _
    have hf (χ : G →* ℂˣ) : fourierCoeff (φ a) χ ∈ C := by
      rw [fourierCoeff_def]
      apply C.sum_mem
      intro g _
      rw [hφ]
      exact C.mul_mem (a.coeff g).property (hchar χ g)
    let c : (G →* ℂˣ) → C := fun χ => ⟨fourierCoeff (φ a) χ, hf χ⟩
    have ha : a = ∑ χ : G →* ℂˣ, c χ • e χ := by
      apply hinj
      simp only [map_sum, hsm, he]
      exact characterIdempotent_expansion G (φ a)
    rw [ha]
    apply Submodule.sum_mem
    intro χ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self χ))
  refine ⟨Module.Basis.mk hli hsp, ?_⟩
  intro χ
  exact Module.Basis.mk_apply hli hsp χ

end NumberField
