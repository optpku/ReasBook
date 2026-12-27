/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_37_Quadratic
public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import NumberFields_Keune_2023.Ch4.Definition_4_32
public import NumberFields_Keune_2023.Ch4.Lemma_4_36
public import NumberFields_Keune_2023.Ch4.Lemma_4_36_Lattice
public import NumberFields_Keune_2023.Ch4.Notation_4_35
public import NumberFields_Keune_2023.Ch4.Proposition_4_145_Reduced
public import NumberFields_Keune_2023.Ch4.Remark_4_151
public import NumberFields_Keune_2023.Ch4.Theorem_4_37_FractionalIdeal
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! # Theorem 4.18 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

open scoped NumberField nonZeroDivisors

namespace NumberField.Quadratic

theorem span_one_isFractionalIdeal_iff_disc_eq_fieldDisc
    {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (ι : K →+* ℂ) (γ : K) (hγ : Complex.IsQuadraticNumber (ι γ)) :
    (∃ I : FractionalIdeal (𝓞 K)⁰ K,
      (I : Submodule (𝓞 K) K).restrictScalars ℤ = Submodule.span ℤ ({(1 : K), γ} : Set K)) ↔
      Complex.quadraticNumberDisc (ι γ) = NumberField.discr K := by
  classical
  obtain ⟨a,b,c,ha,hprim,hroot⟩ := primitive_exists (x := ι γ) hγ
  have hpoly : Complex.HasPrimitiveQuadraticPoly (ι γ) a b c := ⟨ha,hprim,hroot⟩
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  letI : Nontrivial (K ≃ₐ[ℚ] K) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ,hσ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  obtain ⟨⟨_,hd⟩,_,hI⟩ := primitiveQuadraticNumber_lattice_spec ι σ hσ γ hγ a b c hpoly
  have hdeg := (Complex.scaled_quad hγ hpoly).1
  let x := (a:K) * γ
  have hx : ι x = (a:ℂ) * ι γ := by simp [x]
  have hi : IsIntegral ℤ x := by
    apply int_of_quadratic x a b c
    apply ι.injective
    simp only [map_mul, map_sub, map_neg, map_intCast, hx]
    have hh := (Complex.scaled_quad hγ hpoly).2.2.2
    push_cast at hh
    linear_combination hh
  rw [scale_frac γ a ha hi, hI, orderdisc ι x hi (by rw [hx]; exact hdeg), ← hd]
  simp

end NumberField.Quadratic
