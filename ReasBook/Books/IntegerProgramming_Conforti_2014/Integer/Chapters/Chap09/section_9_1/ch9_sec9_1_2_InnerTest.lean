/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Checked

/-! Theorem 9.7(2), inner inclusion. In the coordinates y = C(x − a),
a row of A becomes a row of A C⁻¹. Its maximum on the closed unit ball
is the Euclidean length of that row. Both sides of the resulting test
are rational after squaring a nonnegative slack. -/

open scoped Matrix
open FlatnessGeometry FlatnessSupport

namespace FlatnessBits.InnerTest

variable {m n : ℕ}

/-- Test the supplied inner matrix directly. Reject singular matrices. -/
def check (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) : Bool :=
  let F := A * Checked.shapeInverse C
  let s := b - A *ᵥ a
  decide (C.det ≠ 0 ∧ ∀ i, 0 ≤ s i ∧ F i ⬝ᵥ F i ≤ s i ^ 2)

/-- The normalized row attains the bound, including the zero row by
taking the zero vector in that case. -/
theorem row_iff (u : Fin n → ℚ) (s : ℚ) :
    (0 ≤ s ∧ u ⬝ᵥ u ≤ s^2) ↔
      ∀ v : Fin n → ℝ, euclideanNorm v ≤ 1 →
        (fun j ↦ (u j : ℝ)) ⬝ᵥ v ≤ (s : ℝ) := by
  let r := fun j ↦ (u j : ℝ)
  have hn := euclideanNorm_nonneg r
  have hsq : (u ⬝ᵥ u ≤ s^2) ↔ euclideanNorm r ^ 2 ≤ (s : ℝ)^2 := by
    rw [← dotProduct_self_eq_euclideanNorm_sq]
    simp only [r, dotProduct]
    norm_cast
  rw [hsq]
  constructor
  · rintro ⟨hs,hu⟩ v hv
    have hb := (sq_le_sq₀ hn (by exact_mod_cast hs : (0 : ℝ) ≤ s)).mp hu
    exact (le_abs_self _).trans ((abs_dotProduct_le_euclideanNorm_mul r v).trans
      ((mul_le_mul_of_nonneg_left hv hn).trans (by simpa using hb)))
  · intro hall
    have hmax : euclideanNorm r ≤ (s : ℝ) := by
      by_cases h : euclideanNorm r = 0
      · rw [h]
        simpa using hall 0 (by simp [euclideanNorm])
      · have hunit : euclideanNorm ((euclideanNorm r)⁻¹ • r) ≤ 1 := by
          rw [euclideanNorm_smul, abs_inv, abs_of_nonneg hn, inv_mul_cancel₀ h]
        have H : r ⬝ᵥ (euclideanNorm r)⁻¹ • r ≤ (s : ℝ) := hall _ hunit
        rwa [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_euclideanNorm_sq,
          sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul] at H
    exact ⟨by exact_mod_cast hn.trans hmax, (sq_le_sq₀ hn (hn.trans hmax)).mpr hmax⟩

private theorem shift (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (a : Fin n → ℚ)
    (x : Fin n → ℝ) :
    x ∈ rational_matrix_polyhedron A b ↔
    A.map (Rat.castHom ℝ) *ᵥ (x - fun j ↦ (a j : ℝ)) ≤
      fun i ↦ ((b - A *ᵥ a) i : ℝ) := by
  rw [mem_rational_matrix_polyhedron, Matrix.mulVec_sub]
  simp only [Pi.le_def, Pi.sub_apply, Rat.cast_sub, Matrix.mulVec, dotProduct, Rat.cast_sum,
    Rat.cast_mul, Matrix.map_apply, Rat.coe_castHom, sub_le_sub_iff_right]

theorem check_iff (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) (hc : IsUnit C.det) :
    check A b C a = true ↔ E C a ⊆ rational_matrix_polyhedron A b := by
  simp only [check, decide_eq_true_eq, hc.ne_zero, ne_eq, not_false_eq_true, true_and,
    Checked.inverse_q C hc, row_iff]
  constructor
  · intro h x hx
    rw [mem_E] at hx
    rw [shift A b a]
    intro i
    have H := h i _ hx
    change (((A * C⁻¹).map (Rat.castHom ℝ) *ᵥ
      (C.map (Rat.castHom ℝ) *ᵥ (x - fun j ↦ (a j : ℝ)))) i ≤ _) at H
    rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul C hc, Matrix.mul_one] at H
  · intro h i v hv
    let x := ((C⁻¹).map (Rat.castHom ℝ) *ᵥ v) + (fun j ↦ (a j : ℝ))
    have hx : x ∈ E C a := by
      rw [mem_E, show x - (fun j ↦ (a j : ℝ)) = _ from add_sub_cancel_right _ _,
        Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_nonsing_inv C hc,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      exact hv
    have H := (shift A b a x).mp (h hx)
    unfold x at H
    rw [add_sub_cancel_right, Matrix.mulVec_mulVec, ← Matrix.map_mul] at H
    exact H i

end FlatnessBits.InnerTest
