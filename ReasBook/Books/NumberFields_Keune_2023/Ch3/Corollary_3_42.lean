/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch3.Corollary_3_42_ConjIdeal
public import NumberFields_Keune_2023.Ch3.Proposition_3_41
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Corollary 3.22 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

namespace NumberField

namespace Quadratic

universe u

variable {K : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem mul_conjIdeal_eq_span_absNorm (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1) (I : (Ideal (𝓞 K))⁰) :
    (I : Ideal (𝓞 K)) * (conjIdeal σ I : Ideal (𝓞 K)) =
      Ideal.span {(Ideal.absNorm (I : Ideal (𝓞 K)) : 𝓞 K)} := by
  classical
  have hcard : Fintype.card (Gal(K/ℚ)) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have huniv : Finset.univ = ({1, σ} : Finset (Gal(K/ℚ))) := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hσ.symm, hcard]
  rw [span_absNorm_eq_prod_galoisConj I, huniv, Finset.prod_pair hσ.symm]
  congr 1
  change _ = Ideal.map _ _
  convert! (Ideal.map_id (I : Ideal (𝓞 K))).symm using 2

theorem conjIdeal_class_eq_inv (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1) (I : (Ideal (𝓞 K))⁰) :
    ClassGroup.mk0 (conjIdeal σ I) = (ClassGroup.mk0 I)⁻¹ := by
  apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
  refine ⟨(Ideal.absNorm (I : Ideal (𝓞 K)) : 𝓞 K),
    Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I).ne', ?_⟩
  rw [mul_comm]
  exact mul_conjIdeal_eq_span_absNorm σ hσ I

/-- The product form of `NumberField.Quadratic.conjIdeal_class_eq_inv`: the classes of an ideal and
of its conjugate multiply to the identity of the ideal class group, so conjugation has order
dividing two on the class group. -/
theorem conjIdeal_class_mul_eq_one (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1) (I : (Ideal (𝓞 K))⁰) :
    ClassGroup.mk0 (conjIdeal σ I) * ClassGroup.mk0 I = 1 := by
  rw [conjIdeal_class_eq_inv σ hσ I, inv_mul_cancel]

end Quadratic

end NumberField
