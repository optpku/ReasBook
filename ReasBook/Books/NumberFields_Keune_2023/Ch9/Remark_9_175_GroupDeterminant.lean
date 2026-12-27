/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.MulChar.Duality

@[expose] public section

noncomputable section

universe u v

namespace MulChar

noncomputable instance (priority := 100) instFintype {M : Type u} {R : Type v} [CommMonoid M]
    [CommRing R] [IsDomain R] [Finite Mˣ] : Fintype (MulChar M R) :=
  Fintype.ofFinite _

noncomputable instance instDecidableEq {R : Type u} {R' : Type v} [CommMonoid R]
    [CommMonoidWithZero R'] [DecidableEq R'] : DecidableEq (MulChar R R') :=
  Classical.decEq _

end MulChar

namespace GroupDeterminant

def matrix {G : Type u} [Group G] (f : G → ℂ) : Matrix G G ℂ :=
  Matrix.of fun σ τ ↦ f (σ * τ⁻¹)

/-- Evaluation of the group matrix at a pair of indices: `matrix f σ τ = f (σ * τ⁻¹)`. This gives
the intended reading of `matrix` without unfolding `Matrix.of`. -/
@[simp]
lemma matrix_apply {G : Type u} [Group G] (f : G → ℂ) (σ τ : G) :
    matrix f σ τ = f (σ * τ⁻¹) := by
  rfl

lemma submatrix_ne_one {G : Type u} [Group G] (f : G → ℂ) :
    (matrix f).submatrix Subtype.val Subtype.val =
      Matrix.of (fun σ τ : {x : G // x ≠ 1} ↦ f ((σ : G) * (τ : G)⁻¹)) := by
  rfl

def coeff {G : Type u} [CommMonoid G] [Fintype G] (f : G → ℂ) (χ : MulChar G ℂ) : ℂ :=
  ∑ σ, χ σ * f σ

/-- Evaluation of a character coefficient: `coeff f χ = ∑ σ, χ σ * f σ`. -/
@[simp]
lemma coeff_apply {G : Type u} [CommMonoid G] [Fintype G] (f : G → ℂ) (χ : MulChar G ℂ) :
    coeff f χ = ∑ σ, χ σ * f σ := by
  rfl

lemma coeff_one {G : Type u} [CommGroup G] [Fintype G] (f : G → ℂ) :
    coeff f 1 = ∑ σ, f σ := by
  unfold coeff
  apply Finset.sum_congr rfl
  intro g _
  rw [MulChar.one_apply (Group.isUnit g), one_mul]

end GroupDeterminant

end
