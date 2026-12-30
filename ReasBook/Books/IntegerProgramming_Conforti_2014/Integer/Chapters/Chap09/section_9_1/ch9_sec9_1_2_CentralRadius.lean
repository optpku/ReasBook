/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralScalar

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

noncomputable def rad (v : ι → ℝ) := Real.sqrt (v ⬝ᵥ v)

theorem square (v : ι → ℝ) : rad v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem nn (v : ι → ℝ) : 0 ≤ rad v := Real.sqrt_nonneg _

theorem pos {v : ι → ℝ} (h : v ≠ 0) : 0 < rad v := by
  apply lt_of_le_of_ne (nn v)
  intro he
  apply h
  apply dotProduct_self_eq_zero.mp
  rw [← square,← he]
  norm_num

theorem orthogonal (v z : ι → ℝ) (hz : z ⬝ᵥ z = 1) (a : ℝ) :
    rad (v - (a * (v ⬝ᵥ z)) • z) ^ 2 =
    rad (v - (v ⬝ᵥ z) • z) ^ 2 + (1 - a) ^ 2 * (v ⬝ᵥ z) ^ 2 := by
  simp only [square,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hz,dotProduct_comm z v]
  ring

theorem axial {p s R N T : ℝ} (hp : p ≤ 0) (hs : 0 < s)
    (hn : 0 ≤ N) (he : N ^ 2 = R ^ 2 + (1 - s / 4) ^ 2 * p ^ 2)
    (hf : T ^ 2 = R ^ 2 + p ^ 2) : T + (s / 2) * p ≤ N := by
  have h : -(1 - s / 4) * p ≤ N := by
    apply le_of_sq_le_sq _ hn
    rw [he]
    nlinarith [sq_nonneg R]
  have h' : T ≤ N - (s / 4) * p := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (by positivity) hp).trans hn))
    nlinarith only [he,hf,mul_le_mul_of_nonneg_right h
      (mul_nonneg hs.le (neg_nonneg.mpr hp))]
  nlinarith

theorem contract (v z : ι → ℝ) (hz : z ⬝ᵥ z = 1) {s t X : ℝ}
    (hs : 0 < s) (ht : s ≤ 1 / 64) (hl : s / 2 ≤ t) (hu : t ≤ s)
    (hx : X ≤ rad v) (hy : 0 ≤ v ⬝ᵥ z → X ≤ rad (v - (v ⬝ᵥ z) • z)) :
    X + t * (v ⬝ᵥ z) ≤ (1 + 2 * s ^ 2) * rad (v - (s / 4 * (v ⬝ᵥ z)) • z) := by
  have he := orthogonal v z hz (s / 4)
  have hn := nn (v - (s / 4 * (v ⬝ᵥ z)) • z)
  rcases le_total 0 (v ⬝ᵥ z) with h|h
  · apply (add_le_add (hy h) (mul_le_mul_of_nonneg_right hu h)).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he]
    exact transverse hs ht
  · have hf := orthogonal v z hz 0
    simp only [zero_mul,zero_smul,sub_zero,one_pow,one_mul] at hf
    apply (add_le_add hx (mul_le_mul_of_nonpos_right hl h)).trans
    exact (axial h hs hn he hf).trans (le_mul_of_one_le_left hn (by nlinarith))

end FlatnessBits.Central
