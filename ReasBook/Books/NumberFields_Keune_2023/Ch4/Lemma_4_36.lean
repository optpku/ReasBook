/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Lemma_4_36_Quadratic
public import NumberFields_Keune_2023.Ch4.Lemma_4_36_BasisDiscriminant
public import NumberFields_Keune_2023.Ch4.Lemma_4_36_Lattice
public import NumberFields_Keune_2023.Ch4.Definition_4_34
public import NumberFields_Keune_2023.Ch4.Notation_4_35
public import Mathlib.NumberTheory.NumberField.Basic
public import NumberFields_Keune_2023.Ch4.Remark_4_151

/-! # Lemma 4.17 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

open scoped NumberField

namespace NumberField.Quadratic

theorem primitiveQuadraticNumber_lattice_spec
    {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (ι : K →+* ℂ) (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1)
    (γ : K) (hγ : Complex.IsQuadraticNumber (ι γ)) (a b c : ℤ)
    (hpoly : Complex.HasPrimitiveQuadraticPoly (ι γ) a b c) :
    (Complex.quadraticNumberDisc (ι γ) = Complex.quadraticNumberDisc (ι ((a : K) * γ)) ∧
      (Complex.quadraticNumberDisc (ι γ) : ℚ) =
        Algebra.discr ℚ ![(1 : K), (a : K) * γ]) ∧
    (Submodule.span ℤ ({(a : K), (a : K) * γ} : Set K) *
      Submodule.span ℤ ({(a : K), (a : K) * σ γ} : Set K) =
        (a : K) • Submodule.span ℤ ({(1 : K), (a : K) * γ} : Set K)) ∧
    ((∃ I : Ideal (𝓞 K),
        Submodule.span ℤ ({(a : K), (a : K) * γ} : Set K) =
          (Submodule.map (Algebra.ofId (𝓞 K) K).toLinearMap (I : Submodule (𝓞 K) (𝓞 K))).restrictScalars ℤ) ↔
      Submodule.span ℤ ({(1 : K), (a : K) * γ} : Set K) = (integralClosure ℤ K).toSubmodule) := by
  have hdisc := Complex.quadraticNumberDisc_eq_discrim hγ hpoly
  obtain ⟨hdeg, hprim⟩ := Complex.scaled_quad hγ hpoly
  have hscale := Complex.quadraticNumberDisc_eq_discrim hdeg hprim
  let x := (a : K) * γ
  have hx : ι x = (a : ℂ) * ι γ := by simp [x]
  obtain ⟨hs, hp, ht⟩ := quadtrace ι σ hσ x b (a*c)
    (by rw [hx]; exact hdeg) (by rw [hx]; simpa using hprim.2.2)
  rw [Int.cast_mul] at hp
  have hy : σ x = (a : K) * σ γ := by simp [x]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hdisc, hx, hscale]
    unfold discrim
    ring
  · rw [hdisc, ht]
    unfold discrim
    push_cast
    ring
  · have h := lattice_product x (σ x) a b c hpoly.1 hpoly.2.1 hs hp
    rw [hy] at h
    simpa only [Λ, Int.cast_one] using h
  · simpa only [Λ, Int.cast_one] using
      lattice_ideal_iff x (σ x) a b c hpoly.1 hpoly.2.1 hs hp

end NumberField.Quadratic
