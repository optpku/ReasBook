/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallBoxBlend

namespace FlatnessBits.BallBox
open Columns FlatnessSupport BallGain Precision
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def Preserved (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :=
  Lower X ∧ (∀ i, 0 < X i i) ∧
  directAffineEuclideanBall X x ⊆ rational_matrix_polyhedron A b ∧ Near A b X ∧
  ∀ (D : Shape n) (a : Fin n → ℚ), Lower D →
    ¬ FrameRounding.Valid A b (system D⁻¹ a) →
    BallObjective.Keeps (BallObjective.answer A b D a) X x

theorem protect (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : Lower X) (hp : ∀ i, 0 < X i i)
    (hf : directAffineEuclideanBall X x ⊆ rational_matrix_polyhedron A b)
    (he : ∀ F f, directAffineEuclideanBall F f ⊆ rational_matrix_polyhedron A b →
      |F.det| < X.det * gain n) : Preserved A b X x := by
  have hg : 0 < gain n := by unfold gain; linarith [(small n).1]
  refine ⟨hx,hp,hf,fun F f h => (he F f h).trans_le
    (mul_le_mul_of_nonneg_right (le_abs_self _) hg.le),?_⟩
  intro D a hd hbad
  apply BallObjective.keep A b D a hd X x hx hp hf
  intro hnone
  by_contra! hle
  apply hbad
  apply BallGain.valid A b D a hnone
  intro F f h
  exact (he F f h).trans_le (mul_le_mul_of_nonneg_right hle hg.le)

theorem common (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ), Lower B ∧
      ∀ (V : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), Lower V → (∀ i, 0 ≤ V i i) →
      (∀ j k, |V j k| ≤ mesh (cap A b)) → (∀ j, |v j - mean A b j| ≤ mesh (cap A b)) →
      Preserved A b (mix (share A b) B V) (mix (share A b) c v) := by
  obtain ⟨F,c,hd,hf,hmax⟩ := existsDetMaximalDirectAffineEuclideanBall
    (rationalMatrixPolyhedronConvexBody A b hi hc) hi
  obtain ⟨B,hl,hp,hb,he⟩ := BallGain.reduce A b F c hf hd.ne_zero
  refine ⟨B,c,hl,?_⟩
  intro V v hv hq hm hw
  obtain ⟨ht,ht',hg⟩ := budget A b
  obtain ⟨hp',he'⟩ := volume ht ht' hl hp hv hq
  apply protect A b _ _ (lower hl hv) hp' (blend A b ht ht' hb (initial A b hi hc V v hm hw))
  intro G g h
  apply lt_of_le_of_lt (hmax G g h)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right he'
    (by unfold gain; linarith [(small n).1]))
  rw [he,mul_right_comm]
  simpa using mul_lt_mul_of_pos_right hg (abs_pos.mpr hd.ne_zero)

end FlatnessBits.BallBox
