/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_56_Conductor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Lemma 15.32 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped BigOperators

universe u

namespace NumberField.Modulus

variable {K : Type u} [Field K] [NumberField K]

/-- Evaluate a character represented at `𝔣` on an ideal prime to `𝔣` by choosing a lift of
the ideal's ray class to the inverse limit. This agrees with evaluation of any representative. -/
def valueAtConductor (𝔣 : Modulus K) (χ : globalRayCharacters K)
    (_hχ : Represents 𝔣 χ) (𝔞 : 𝔣.coprimeSubgroup) : ℂˣ :=
  χ.1 (Classical.choose (rayClassLimit.proj_surjective 𝔣 (RayClassGroup.mk 𝔣 𝔞)))

/-- Evaluation depends only on the ideal's ray class at the conductor. -/
theorem valueAtConductor_eq_of_representative (𝔣 : Modulus K) (χ : globalRayCharacters K)
    (hχ : Represents 𝔣 χ) (ψ : DirichletChar K 𝔣)
    (hψ : rayCharacterPullback 𝔣 ψ = χ.1) (𝔞 : 𝔣.coprimeSubgroup) :
    valueAtConductor 𝔣 χ hχ 𝔞 = ψ (RayClassGroup.mk 𝔣 𝔞) := by
  unfold valueAtConductor
  rw [← hψ]
  change ψ (rayClassLimit.proj 𝔣
    (Classical.choose (rayClassLimit.proj_surjective 𝔣 (RayClassGroup.mk 𝔣 𝔞)))) =
      ψ (RayClassGroup.mk 𝔣 𝔞)
  rw [Classical.choose_spec (rayClassLimit.proj_surjective 𝔣 (RayClassGroup.mk 𝔣 𝔞))]

/-- Evaluation at an ideal prime to the subgroup conductor is multiplicative in the character. -/
def subgroupEvaluation (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] (𝔞 : (subgroupConductor X).coprimeSubgroup) :
    X →* ℂ where
  toFun χ := (valueAtConductor (subgroupConductor X) χ.1
    (represents_subgroupConductor X χ.1 χ.2) 𝔞 : ℂ)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem sum_eq_card_of_forall_eq_one (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] (𝔞 : (subgroupConductor X).coprimeSubgroup)
    (h : ∀ χ : X, subgroupEvaluation X 𝔞 χ = 1) :
    (∑ χ : X, subgroupEvaluation X 𝔞 χ) = (Fintype.card X : ℂ) := by
  simp [h]

/-- Multiplication by a point whose character value is different from one forces the sum to vanish. -/
private theorem sum_eq_zero_of_nontrivial_eval {G : Type u} [Group G] [Fintype G]
    (f : G →* ℂ) (x : G) (hx : f x ≠ 1) : (∑ y : G, f y) = 0 := by
  have hm : f x * (∑ y : G, f y) = ∑ y : G, f y := by
    rw [Finset.mul_sum]
    calc
      (∑ y : G, f x * f y) = ∑ y : G, f (Equiv.mulLeft x y) := by
        apply Finset.sum_congr rfl
        intro y _
        exact (map_mul f x y).symm
      _ = _ := Equiv.sum_comp (Equiv.mulLeft x) f
  have hz : (f x - 1) * (∑ y : G, f y) = 0 := by
    rw [sub_mul, one_mul, hm, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hx)

theorem sum_eq_zero_of_exists_ne_one (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] (𝔞 : (subgroupConductor X).coprimeSubgroup)
    (h : ∃ χ : X, subgroupEvaluation X 𝔞 χ ≠ 1) :
    (∑ χ : X, subgroupEvaluation X 𝔞 χ) = 0 := by
  obtain ⟨χ, hχ⟩ := h
  exact sum_eq_zero_of_nontrivial_eval (subgroupEvaluation X 𝔞) χ hχ

end NumberField.Modulus

end
