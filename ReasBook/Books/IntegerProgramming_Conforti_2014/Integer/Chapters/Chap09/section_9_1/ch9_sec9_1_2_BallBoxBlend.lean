/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallBoxSize

namespace FlatnessBits.BallBox
open Columns FlatnessSupport BallGain Precision
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

noncomputable def mix {E : Type} [Add E] [SMul ℝ E] (t : ℝ) (B V : E) :=
  (1 - t) • B + t • V

variable {B V : Matrix (Fin n) (Fin n) ℝ} {c v : Fin n → ℝ} {t : ℝ}

theorem blend (ht : 0 < t) (ht' : t < 1)
    (hb : directAffineEuclideanBall B c ⊆ rational_matrix_polyhedron A b)
    (hv : directAffineEuclideanBall V v ⊆ rational_matrix_polyhedron A b) :
    directAffineEuclideanBall (mix t B V) (mix t c v) ⊆ rational_matrix_polyhedron A b := by
  rintro _ ⟨y,hy,rfl⟩
  have h := rationalMatrixPolyhedronConvex A b (hb ⟨y,hy,rfl⟩) (hv ⟨y,hy,rfl⟩)
    (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
  simp only [mix,Matrix.add_mulVec,Matrix.smul_mulVec,smul_add] at h ⊢
  rw [add_add_add_comm]
  exact h

theorem lower (hb : Lower B) (hv : Lower V) : Lower (mix t B V) := by
  intro i j h
  simp [mix,hb i j h,hv i j h]

theorem volume (ht : 0 < t) (ht' : t < 1)
    (hb : Lower B) (hp : ∀ i, 0 < B i i) (hv : Lower V) (hq : ∀ i, 0 ≤ V i i) :
    (∀ i, 0 < mix t B V i i) ∧ (1 - t)^n * B.det ≤ (mix t B V).det := by
  have hlo (i) : (1 - t) * B i i ≤ mix t B V i i := by
    simp only [mix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (hq i))
  have hn (i) := mul_pos (sub_pos.mpr ht') (hp i)
  refine ⟨fun i => (hn i).trans_le (hlo i),?_⟩
  rw [Matrix.det_of_lowerTriangular B (fun i j h => hb i j h),
      Matrix.det_of_lowerTriangular (mix t B V) (fun i j h => lower hb hv i j h)]
  calc
    _ = ∏ i, ((1 - t) * B i i) := by simp [Finset.prod_mul_distrib]
    _ ≤ _ := Finset.prod_le_prod (fun i _ => (hn i).le) (fun i _ => hlo i)

end FlatnessBits.BallBox
