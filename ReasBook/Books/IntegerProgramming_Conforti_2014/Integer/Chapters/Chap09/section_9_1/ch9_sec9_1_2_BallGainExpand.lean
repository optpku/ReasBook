/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallGainMatrix

/-! If a point escapes the proposed outer dilation, enlarge the inner
ellipsoid while preserving each of the original halfspaces. -/
namespace FlatnessBits.BallGain
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)

theorem expanded (hn : 0 < n) (z : Fin n → ℝ) (hz : euclideanNorm z = 1)
    (h : directAffineEuclideanBall B c ⊆ rational_matrix_polyhedron A b)
    (ht : c + B *ᵥ ((n + 1 : ℝ) • z) ∈ rational_matrix_polyhedron A b) :
    directAffineEuclideanBall (B * stretch z) (c + B *ᵥ (shift n • z)) ⊆
      rational_matrix_polyhedron A b := by
  let R := A.map (Rat.castHom ℝ)
  let s := (fun i => (b i : ℝ)) - R *ᵥ c
  have hu : ∀ i, euclideanNorm ((R * B) i) ≤ s i := (BallCut.feasible_iff A b B c).mp h
  rw [mem_rational_matrix_polyhedron,Matrix.mulVec_add,add_comm,← le_sub_iff_add_le,
    Matrix.mulVec_mulVec,Matrix.mulVec_smul] at ht
  rw [BallCut.feasible_iff]
  dsimp only
  intro i
  have hl := row_le hn ((R * B) i) z (s i) hz (hu i) (ht i)
  rw [← Matrix.mul_assoc,Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sub_sub]
  exact hl

theorem normalized (y : Fin n → ℝ) (hy : n + 1 < euclideanNorm y) :
    0 < n ∧ ∃ z : Fin n → ℝ, euclideanNorm z = 1 ∧
      ∀ (u : Fin n → ℝ) (s : ℝ), 0 ≤ s → u ⬝ᵥ y ≤ s → (n + 1 : ℝ) * (u ⬝ᵥ z) ≤ s := by
  have hp : 0 < euclideanNorm y := by linarith [show (0 : ℝ) ≤ n by positivity]
  have hn : 0 < n := by
    by_contra! h
    have he : y = 0 := by
      ext i
      exact False.elim (by have := i.isLt; omega)
    exact hp.ne' (euclideanNorm_eq_zero.mpr he)
  refine ⟨hn,(euclideanNorm y)⁻¹ • y,?_,?_⟩
  · rw [euclideanNorm_smul,abs_inv,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  · intro u s hs hu
    rw [dotProduct_smul,smul_eq_mul,← mul_assoc,← div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (mul_le_of_le_one_left hs ((div_le_one hp).mpr hy.le))

theorem escape (y : Fin n → ℝ) (hy : n + 1 < euclideanNorm y)
    (h : directAffineEuclideanBall B c ⊆ rational_matrix_polyhedron A b)
    (hx : c + B *ᵥ y ∈ rational_matrix_polyhedron A b) :
    ∃ (F : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ),
      directAffineEuclideanBall F f ⊆ rational_matrix_polyhedron A b ∧
      |B.det| * gain n ≤ |F.det| := by
  obtain ⟨hn,z,hz,hh⟩ := normalized y hy
  refine ⟨B * stretch z,c + B *ᵥ (shift n • z),expanded A b B c hn z hz h ?_,?_⟩
  · rw [mem_rational_matrix_polyhedron,Matrix.mulVec_add,add_comm,← le_sub_iff_add_le,
      Matrix.mulVec_mulVec] at hx ⊢
    rw [Matrix.mulVec_smul]
    intro i
    have hu := (BallCut.feasible_iff A b B c).mp h i
    exact hh _ _ ((euclideanNorm_nonneg _).trans hu) (hx i)
  · rw [Matrix.det_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left ((determinant hn z hz).trans (le_abs_self _)) (abs_nonneg _)

end FlatnessBits.BallGain
