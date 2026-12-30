/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralImage

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]

theorem preserve {B : Matrix ι ι ℝ} {c x d z : ι → ℝ}
    (hx : Holds B c x) (hd : d ⬝ᵥ (x - c) ≤ 0)
    {r : ℝ} (hr : 0 < r) (hz : z = r⁻¹ • (d ᵥ* B)) (hu : z ⬝ᵥ z = 1)
    {s t : ℝ} (hs : 0 < s) (ht : s ≤ 1 / 64) (hl : s / 2 ≤ t) (hh : t ≤ s)
    (v : ι → ℝ) :
    (1 + s ^ 2) * (v ⬝ᵥ (x - (c - t • (B *ᵥ z)))) ≤ rad (v ᵥ* (B * cut s z)) := by
  rw [sub_sub_eq_add_sub,add_sub_right_comm,dotProduct_add,dotProduct_smul,
    smul_eq_mul,Matrix.dotProduct_mulVec,← Matrix.vecMul_vecMul,cut_row]
  have he := contract (v ᵥ* B) z hu hs ht hl hh (hx v) (projected hx hd hr hz v)
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 + s ^ 2)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (nn _)
  nlinarith [mul_le_mul_of_nonneg_right (show s ^ 2 ≤ 1 / 2 by nlinarith) (sq_nonneg s)]

theorem cut_volume (z : ι → ℝ) (hz : z ⬝ᵥ z = 1) :
    let s := (rate (Fintype.card ι) : ℝ)
    0 < (cut s z).det ∧ (cut s z).det ≤ 1 - s / 8 := by
  intro s
  obtain ⟨hp,hq,hr⟩ := rate_bounds (Fintype.card ι)
  rw [cut_det s z hz]
  exact ⟨mul_pos (by positivity) (by unfold s; linarith),decay _ hp hq hr⟩

end FlatnessBits.Central
