/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralRadius

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

def Holds (B : Matrix ι ι ℝ) (c x : ι → ℝ) :=
  ∀ v : ι → ℝ, v ⬝ᵥ (x - c) ≤ rad (v ᵥ* B)

theorem scale (u : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    rad (a • u) = a * rad u := by
  apply (sq_eq_sq₀ (nn _) (mul_nonneg ha (nn _))).mp
  rw [mul_pow,square,square,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem projected {B : Matrix ι ι ℝ} {c x d z : ι → ℝ}
    (hx : Holds B c x) (hd : d ⬝ᵥ (x - c) ≤ 0)
    {r : ℝ} (hr : 0 < r) (hz : z = r⁻¹ • (d ᵥ* B))
    (v : ι → ℝ) (hp : 0 ≤ (v ᵥ* B) ⬝ᵥ z) :
    v ⬝ᵥ (x - c) ≤ rad (v ᵥ* B - ((v ᵥ* B) ⬝ᵥ z) • z) := by
  let p := (v ᵥ* B) ⬝ᵥ z
  have h := hx (v - p • r⁻¹ • d)
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    Matrix.sub_vecMul,Matrix.smul_vecMul,Matrix.smul_vecMul,← hz] at h
  have hc := mul_nonpos_of_nonneg_of_nonpos hp
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hr).le hd)
  apply le_trans _ h
  unfold p
  linarith only [hc]

variable [DecidableEq ι]

noncomputable def cut (s : ℝ) (z : ι → ℝ) : Matrix ι ι ℝ :=
  (1 + 4 * s ^ 2) • (1 + (-(s / 4)) • Matrix.vecMulVec z z)

theorem cut_det (s : ℝ) (z : ι → ℝ) (hz : z ⬝ᵥ z = 1) :
    (cut s z).det = (1 + 4 * s ^ 2) ^ Fintype.card ι * (1 - s / 4) := by
  rw [cut,Matrix.det_smul,← Matrix.smul_vecMulVec,Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul,hz]
  ring

theorem cut_row (s : ℝ) (u z : ι → ℝ) :
    rad (u ᵥ* cut s z) = (1 + 4 * s ^ 2) * rad (u - (s / 4 * (u ⬝ᵥ z)) • z) := by
  rw [cut,Matrix.vecMul_smul,scale _ (by positivity),Matrix.vecMul_add,
    Matrix.vecMul_one,Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,smul_smul,
    neg_mul,neg_smul,sub_eq_add_neg]

end FlatnessBits.Central
