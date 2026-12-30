/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

open scoped Matrix

/- Definition 4.2-extra-1 (1): a matrix is totally unimodular exactly when every square
submatrix has determinant `0`, `1`, or `-1`. In mathlib this is the canonical predicate
`Matrix.IsTotallyUnimodular`, and `Matrix.isTotallyUnimodular_iff` is its square-submatrix
characterization. -/
recall Matrix.IsTotallyUnimodular
recall Matrix.isTotallyUnimodular_iff

/- Definition 4.2-extra-1 (2): it follows from total unimodularity that every entry of the matrix
is `0`, `1`, or `-1`. In mathlib this is the theorem `Matrix.IsTotallyUnimodular.apply`. -/
recall Matrix.IsTotallyUnimodular.apply

private def exampleMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(-1 : ℤ), 1, 0; 1, 0, 1; 0, 1, 1]

private theorem exampleMatrix_minor_det_mem_range_fin_zero :
    ∀ f : Fin 0 → Fin 3, ∀ g : Fin 0 → Fin 3, f.Injective → g.Injective →
      (exampleMatrix.submatrix f g).det ∈ Set.range SignType.cast := by
  intro f g _ _
  refine ⟨1, ?_⟩
  simp [exampleMatrix]

private lemma exampleMatrix_sign {x : ℤ} (h : x = 0 ∨ x = 1 ∨ x = -1) :
    x ∈ Set.range SignType.cast := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨-1, rfl⟩

private theorem exampleMatrix_minor_det_mem_range_fin_one :
    ∀ f : Fin 1 → Fin 3, ∀ g : Fin 1 → Fin 3, f.Injective → g.Injective →
      (exampleMatrix.submatrix f g).det ∈ Set.range SignType.cast := by
  intro f g _ _
  rw [Matrix.det_fin_one, Matrix.submatrix_apply]
  apply exampleMatrix_sign
  have entries : ∀ i j, exampleMatrix i j = 0 ∨ exampleMatrix i j = 1 ∨
      exampleMatrix i j = -1 := by decide
  exact entries _ _

private theorem exampleMatrix_minor_det_mem_range_fin_two :
    ∀ f : Fin 2 → Fin 3, ∀ g : Fin 2 → Fin 3, f.Injective → g.Injective →
      (exampleMatrix.submatrix f g).det ∈ Set.range SignType.cast := by
  intro f g _ _
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply]
  apply exampleMatrix_sign
  have minors : ∀ i j k l,
      let d := exampleMatrix i k * exampleMatrix j l - exampleMatrix i l * exampleMatrix j k
      d = 0 ∨ d = 1 ∨ d = -1 := by decide
  exact minors (f 0) (f 1) (g 0) (g 1)

private theorem exampleMatrix_minor_det_mem_range_fin_three :
    ∀ f : Fin 3 → Fin 3, ∀ g : Fin 3 → Fin 3, f.Injective → g.Injective →
      (exampleMatrix.submatrix f g).det ∈ Set.range SignType.cast := by
  intro f g hf hg
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let e' := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  have h : exampleMatrix.det = 0 := by
    rw [Matrix.det_fin_three]
    decide
  have hminor : |(exampleMatrix.submatrix f g).det| = |exampleMatrix.det| :=
    Matrix.abs_det_submatrix_equiv_equiv e e' exampleMatrix
  rw [h, abs_zero, abs_eq_zero] at hminor
  exact exampleMatrix_sign (.inl hminor)

private theorem exampleMatrix_isTotallyUnimodular : exampleMatrix.IsTotallyUnimodular := by
  intro k f g hf hg
  have hk : k ≤ 3 := by
    simpa using Fintype.card_le_of_injective f hf
  interval_cases k
  · exact exampleMatrix_minor_det_mem_range_fin_zero f g hf hg
  · exact exampleMatrix_minor_det_mem_range_fin_one f g hf hg
  · exact exampleMatrix_minor_det_mem_range_fin_two f g hf hg
  · exact exampleMatrix_minor_det_mem_range_fin_three f g hf hg

/-- Definition 4.2-extra-1: the matrix
`!![-1, 1, 0; 1, 0, 1; 0, 1, 1]` is totally unimodular. -/
theorem definition_4_2_extra_1_example_matrix_isTotallyUnimodular :
    ((!![(-1 : ℤ), 1, 0; 1, 0, 1; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ)).IsTotallyUnimodular := by
  simpa [exampleMatrix] using exampleMatrix_isTotallyUnimodular
