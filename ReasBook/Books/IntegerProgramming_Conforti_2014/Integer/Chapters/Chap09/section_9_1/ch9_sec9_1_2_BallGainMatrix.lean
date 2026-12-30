/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallGainScalar

namespace FlatnessBits.BallGain
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ}

noncomputable def stretch (z : Fin n → ℝ) :=
  side n • (1 : Matrix (Fin n) (Fin n) ℝ) +
  (shift n + step n) • Matrix.vecMulVec z z

theorem determinant (hn : 0 < n) (z : Fin n → ℝ) (hz : euclideanNorm z = 1) :
    gain n ≤ (stretch z).det := by
  let c := (shift n + step n) / side n
  have hb := (bounds hn).1
  have he : stretch z = side n •
      (1 + Matrix.vecMulVec (c • z) z : Matrix (Fin n) (Fin n) ℝ) := by
    rw [smul_add,Matrix.smul_vecMulVec,smul_smul,show side n * c = shift n + step n by
      unfold c; field_simp]
    rfl
  rw [he,Matrix.det_smul,Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,
    dotProduct_self_eq_euclideanNorm_sq,hz,one_pow,smul_eq_mul,mul_one,Fintype.card_fin]
  exact increase hn

theorem transform (u z : Fin n → ℝ) :
    u ᵥ* stretch z = side n • u + ((shift n + step n) * (u ⬝ᵥ z)) • z := by
  rw [stretch,Matrix.vecMul_add,Matrix.vecMul_smul,Matrix.vecMul_one,Matrix.vecMul_smul,
    Matrix.vecMul_vecMulVec,smul_smul]

theorem length_sq (u z : Fin n → ℝ) (hz : euclideanNorm z = 1) :
    euclideanNorm (u ᵥ* stretch z) ^ 2 =
    side n ^ 2 * euclideanNorm u ^ 2 +
      ((1 + shift n) ^ 2 - side n ^ 2) * (u ⬝ᵥ z) ^ 2 := by
  have h : z ⬝ᵥ z = 1 := by rw [dotProduct_self_eq_euclideanNorm_sq,hz,one_pow]
  rw [transform,← dotProduct_self_eq_euclideanNorm_sq,add_dotProduct,
    dotProduct_add,dotProduct_add]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,h,dotProduct_comm z u,
    dotProduct_self_eq_euclideanNorm_sq,side]
  ring

theorem row_le (hn : 0 < n) (u z : Fin n → ℝ) (s : ℝ)
    (hz : euclideanNorm z = 1) (hu : euclideanNorm u ≤ s)
    (ht : (n + 1 : ℝ) * (u ⬝ᵥ z) ≤ s) :
    euclideanNorm (u ᵥ* stretch z) ≤ s - shift n * (u ⬝ᵥ z) := by
  have hs := (euclideanNorm_nonneg u).trans hu
  have hl : |u ⬝ᵥ z| ≤ s := by
    apply (abs_dotProduct_le_euclideanNorm_mul _ _).trans
    rwa [hz,mul_one]
  obtain ⟨hp,hb⟩ := slab hn hs (abs_le.mp hl).1 ht
  apply (sq_le_sq₀ (euclideanNorm_nonneg _) hp).mp
  rw [length_sq u z hz]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (euclideanNorm_nonneg _) hs).mpr hu) (sq_nonneg _)) le_rfl) hb

end FlatnessBits.BallGain
