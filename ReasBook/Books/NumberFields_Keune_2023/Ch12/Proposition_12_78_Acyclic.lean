/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Definition_12_64_GaloisModule
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section

universe u v

open Module

namespace GaloisModule

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

def IsAcyclic (A : GaloisModule K L) : Prop :=
  ∀ H : Subgroup Gal(L/K),
    Function.Bijective fun x : A.obj (IntermediateField.fixedField H) => Nat.card Gal(L/K) • x

/-- Unfolding of `IsAcyclic`: multiplication by `n = Nat.card Gal(L/K)` is bijective on `A(L^H)` for
every subgroup `H ≤ G`. -/
theorem IsAcyclic.smul_bijective {A : GaloisModule K L} (hac : A.IsAcyclic)
    (H : Subgroup Gal(L/K)) :
    Function.Bijective fun x : A.obj (IntermediateField.fixedField H) => Nat.card Gal(L/K) • x :=
  hac H

theorem IsAcyclic.smul_fixedSubgroup_bijective {A : GaloisModule K L} (hac : A.IsAcyclic)
    (H : Subgroup Gal(L/K)) :
    Function.Bijective fun x : A.fixedSubgroup H => Nat.card Gal(L/K) • x := by
  have htop : Function.Bijective (fun x : A.obj ⊤ => Nat.card Gal(L/K) • x) := by
    rw [← IntermediateField.fixedField_bot (F := K) (E := L)]
    exact hac.smul_bijective (⊥ : Subgroup Gal(L/K))
  constructor
  · intro a b hab
    apply Subtype.ext
    exact htop.1 (congrArg Subtype.val hab)
  · intro a
    obtain ⟨b, hb⟩ := htop.2 a.val
    change Nat.card Gal(L/K) • b = a.val at hb
    have hmem : b ∈ A.fixedSubgroup H := by
      intro σ hσ
      apply htop.1
      change Nat.card Gal(L/K) • A.autMap σ b = Nat.card Gal(L/K) • b
      rw [← map_nsmul, hb, a.property σ hσ]
    exact ⟨⟨b, hmem⟩, Subtype.ext hb⟩

/-- `IsAcyclic` with the order `n` of the Galois group written as the degree of the extension: for
a finite Galois extension `L : K` multiplication by `n = #G` is multiplication by
`[L : K] = finrank K L`, by `IsGalois.card_aut_eq_finrank`. -/
theorem isAcyclic_iff_finrank [FiniteDimensional K L] [IsGalois K L] (A : GaloisModule K L) :
    A.IsAcyclic ↔ ∀ H : Subgroup Gal(L/K),
      Function.Bijective fun x : A.obj (IntermediateField.fixedField H) => finrank K L • x := by
  unfold IsAcyclic
  rw [IsGalois.card_aut_eq_finrank]

theorem isAcyclic_card_smul_bijective [Finite (Gal(L/K))] (A : GaloisModule K L)
    (hac : A.IsAcyclic) (H : Subgroup Gal(L/K)) :
    Function.Bijective fun x : A.fixedSubgroup H => Nat.card H • x := by
  have h := IsAcyclic.smul_fixedSubgroup_bijective hac H
  rw [← H.card_mul_index] at h
  constructor
  · intro x y he
    apply h.1
    change (Nat.card H * H.index) • x = (Nat.card H * H.index) • y
    simpa only [mul_nsmul] using congrArg (fun a => H.index • a) he
  · intro x
    obtain ⟨y, hy⟩ := h.2 x
    refine ⟨H.index • y, ?_⟩
    change (Nat.card H * H.index) • y = x at hy
    simpa only [mul_comm (Nat.card H) H.index, mul_nsmul] using hy

end GaloisModule
