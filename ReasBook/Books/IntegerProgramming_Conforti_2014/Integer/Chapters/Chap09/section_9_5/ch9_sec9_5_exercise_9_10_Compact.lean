/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10

/-! Compactness under the real affine substitution from (9.9).
Neither a lattice point nor a full-dimensional section is required. -/

namespace FlatnessBits

open scoped Matrix
variable {m n k : ℕ}

/-- The substitution carries the entire real reduced polyhedron into the
original one, including when the selected layer is infeasible. -/
theorem reduced_mem_iff (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (D : Matrix (Fin n) (Fin k) ℤ) (x₀ : Fin n → ℤ) (y : Fin k → ℝ) :
    y ∈ rational_matrix_polyhedron (A * D.map (Int.castRingHom ℚ))
        (fun i ↦ b i - (A *ᵥ fun j ↦ (x₀ j : ℚ)) i) ↔
      (fun j ↦ (x₀ j : ℝ)) + D.map (Int.castRingHom ℝ) *ᵥ y ∈
        rational_matrix_polyhedron A b := by
  have ht : A.map (Rat.castHom ℝ) *ᵥ (fun j ↦ (x₀ j : ℝ)) =
      (fun i ↦ ((A *ᵥ fun j ↦ (x₀ j : ℚ)) i : ℝ)) := by
    funext i
    simp [Matrix.mulVec,dotProduct]
  have hm : A.map (Rat.castHom ℝ) * D.map (Int.castRingHom ℝ) =
      (A * D.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [mem_rational_matrix_polyhedron,mem_rational_matrix_polyhedron,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,ht,hm]
  simp only [Pi.le_def, Pi.add_apply, Rat.cast_sub]
  apply forall_congr'
  intro i
  rw [le_sub_iff_add_le,add_comm]

/-- The last rows of the inverse undo the last columns of T. -/
theorem tail_left_inverse (T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hT : IsUnit T.det) :
    ((T⁻¹).submatrix Fin.succ id).map (Int.castRingHom ℝ) *
      (T.submatrix id Fin.succ).map (Int.castRingHom ℝ) = 1 := by
  rw [← Matrix.map_mul, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.nonsing_inv_mul T hT,Matrix.submatrix_one _ (Fin.succ_injective n)]
  ext i j
  simp [Matrix.one_apply,apply_ite]

/-- A continuous left inverse takes the compact parent to a compact
superset of the reduced system, which is closed by its inequalities. -/
theorem reduced_compact (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (x₀ : Fin (n+1) → ℤ)
    (hT : IsUnit T.det) (hc : IsCompact (rational_matrix_polyhedron A b)) :
    IsCompact (rational_matrix_polyhedron
      (A * (T.submatrix id Fin.succ).map (Int.castRingHom ℚ))
      (fun i ↦ b i - (A *ᵥ fun j ↦ (x₀ j : ℚ)) i)) := by
  let B := ((T⁻¹).submatrix Fin.succ id).map (Int.castRingHom ℝ)
  let x : Fin (n+1) → ℝ := fun j ↦ (x₀ j : ℝ)
  let g : (Fin (n+1) → ℝ) → (Fin n → ℝ) := fun u ↦ B *ᵥ (u - x)
  have hg : Continuous g :=
    B.mulVecLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  apply (hc.image hg).of_isClosed_subset
  · exact isClosed_polyhedron_le_set_local _ _
  · intro y hy
    refine ⟨_, (reduced_mem_iff A b (T.submatrix id Fin.succ) x₀ y).mp hy, ?_⟩
    unfold g x B
    rw [add_sub_cancel_left,Matrix.mulVec_mulVec,tail_left_inverse T hT,Matrix.one_mulVec]

end FlatnessBits
