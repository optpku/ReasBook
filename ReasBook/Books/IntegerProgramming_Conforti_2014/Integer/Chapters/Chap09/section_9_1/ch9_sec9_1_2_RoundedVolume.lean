/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedError

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]

theorem volume_error {T U : State ι} {w : ι → ℝ} {b : ℕ}
    (hb : Box T w (grid b)) (hv : 0 < volume T)
    (hc : Close T U (grid (places (Fintype.card ι) b))) :
    0 < volume U ∧ volume U ≤ volume T * (1 + (rate (Fintype.card ι) : ℝ)^2 / 8) := by
  let E := (realMat T.1)⁻¹ * (realMat U.1 - realMat T.1)
  have h (i j : ι) : |E i j| ≤ tol (Fintype.card ι) := by
    have hr (t : ι) : |(realMat T.1)⁻¹ i t| * grid b ≤ 1 := by
      rw [← le_div_iff₀ (grid_pos b),one_div]
      exact inverse_bound (grid_pos b) hb hv _ _
    have hd := dot_error zero_le_one b hr (e := fun t => (realMat U.1 - realMat T.1) t j)
      (fun t => hc.1 t j)
    rw [mul_one] at hd
    exact hd
  have hu := isUnit_iff_ne_zero.mpr (abs_pos.mp hv)
  have he : realMat U.1 = realMat T.1 * (1 + E) := by
    unfold E
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul,add_sub_cancel]
  obtain ⟨hp,ht,_,_,hf⟩ := costs (Fintype.card ι)
  obtain ⟨hs,hs',_⟩ := rate_bounds (Fintype.card ι)
  obtain ⟨hl,hh⟩ := abs_le.mp ((det_gap E hp.le ht h).trans hf)
  have hn : 0 < (1 + E).det := by nlinarith
  have hm : volume U = volume T * (1 + E).det := by
    unfold volume
    rw [he,Matrix.det_mul,abs_mul,abs_of_pos hn]
  rw [hm]
  exact ⟨mul_pos hv hn,mul_le_mul_of_nonneg_left (by linarith) hv.le⟩

end FlatnessBits.Rounded
