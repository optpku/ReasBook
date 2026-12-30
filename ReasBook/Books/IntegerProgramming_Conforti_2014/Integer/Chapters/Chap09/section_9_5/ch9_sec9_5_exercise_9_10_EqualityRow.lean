/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_3_theorem_9_10

/-! Exercise 9.10. When the affine hull is proper, one of the input rows
itself supplies an integral direction of zero width after clearing denominators.
Its data size is controlled even if the input has redundant rows. -/

open scoped Matrix

namespace FlatnessBits.EqualityRow

variable {m n : ℕ}

/-- The denominator-cleared row keeps the exact right-hand side up to the same scale. -/
theorem exists_scaled_eq (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hne : (rational_matrix_polyhedron A b).Nonempty)
    (h : affineSpan ℝ (rational_matrix_polyhedron A b) ≠ ⊤) :
    ∃ i : Fin m, common_denominator_scaled_vector (A i) ≠ 0 ∧
      ∀ x ∈ rational_matrix_polyhedron A b,
        integral_direction_linear_form (common_denominator_scaled_vector (A i)) x =
          (rational_vector_common_denominator (A i) : ℝ) * (b i : ℝ) := by
  let A' := A.map (Rat.castHom ℝ)
  let b' := fun j ↦ (b j : ℝ)
  obtain ⟨i, hi⟩ := existsRationalEqualityRow_of_notFullAffineSpan A b hne h
  have heq := (is_implicit_equality_iff_matrix_polyhedron_subset_hyperplane A' b' i.1).mp i.2
  have hscale := common_denominator_scaled_vector_eq_smul_real (A i.1)
  refine ⟨i.1, ?_, ?_⟩
  · intro hz
    have hd : (rational_vector_common_denominator (A i.1) : ℝ) ≠ 0 := by
      exact_mod_cast rational_vector_common_denominator_ne_zero (A i.1)
    apply hi
    change (fun j ↦ (A i.1 j : ℝ)) = 0
    apply Or.resolve_left _ hd
    apply smul_eq_zero.mp
    rw [← hscale, hz]
    ext j
    simp
  · intro x hx
    have hdot : (fun j ↦ (A i.1 j : ℝ)) ⬝ᵥ x = (b i.1 : ℝ) := heq hx
    change (fun j ↦ (common_denominator_scaled_vector (A i.1) j : ℝ)) ⬝ᵥ x = _
    rw [hscale, smul_dotProduct, hdot, smul_eq_mul]

theorem exists_constant (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hne : (rational_matrix_polyhedron A b).Nonempty)
    (h : affineSpan ℝ (rational_matrix_polyhedron A b) ≠ ⊤) :
    ∃ i : Fin m, common_denominator_scaled_vector (A i) ≠ 0 ∧
      ∀ x ∈ rational_matrix_polyhedron A b, ∀ y ∈ rational_matrix_polyhedron A b,
        integral_direction_linear_form (common_denominator_scaled_vector (A i)) x =
          integral_direction_linear_form (common_denominator_scaled_vector (A i)) y := by
  obtain ⟨i, hi, heq⟩ := exists_scaled_eq A b hne h
  exact ⟨i, hi, fun x hx y hy ↦ (heq x hx).trans (heq y hy).symm⟩

/-- A size bound for every candidate direction in a scan of the original rows. -/
theorem encoding_le (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    EncodingSize.integerVector (common_denominator_scaled_vector (A i)) ≤
      n * rational_linear_system_encoding_size A b := by
  refine (common_denominator_scaled_vector_encoding_size_le (A i)).trans (Nat.mul_le_mul_left n ?_)
  have hrow : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun j ↦ EncodingSize.rationalVector (A j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hrow.trans (Nat.le_add_right _ _)

/-- Total size of the candidate list, without charging for repeated copies of the matrix. -/
theorem sum_encoding_le (A : Matrix (Fin m) (Fin n) ℚ) :
    ∑ i, EncodingSize.integerVector (common_denominator_scaled_vector (A i)) ≤
      n * rational_matrix_encoding_size A := by
  rw [rational_matrix_encoding_size, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ common_denominator_scaled_vector_encoding_size_le (A i)

end FlatnessBits.EqualityRow
