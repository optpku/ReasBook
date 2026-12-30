/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedVolume

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

theorem safe_decay (k : ℕ) {s : ℝ} (hs : 0 < s) (ht : s ≤ 1 / 64)
    (hk : (k : ℝ) * s ≤ 1 / 64) :
    (1 + 4 * s ^ 2) ^ k * (1 - s / 4) * (1 + s ^ 2 / 8) ≤ 1 - s / 8 := by
  let x := 4 * s ^ 2
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := by unfold x; nlinarith
  have ha : (k : ℝ) * x ≤ s / 16 := by
    unfold x
    nlinarith [mul_le_mul_of_nonneg_right hk hs.le]
  have hb : 1 - s / 16 ≤ (1 - x) ^ k := by
    have h := one_add_mul_le_pow (by linarith : -2 ≤ -x) k
    rw [sub_eq_add_neg 1 x]
    linarith
  have hc : (1 + x) ^ k * (1 - s / 16) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1 + x) ^ k)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  rw [mul_assoc]
  calc
    _ ≤ (1 + x) ^ k * ((1 - s / 16) * (1 - s / 8)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hs.le (sq_nonneg s)]) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by linarith) hc

variable [DecidableEq ι]

theorem shrink (S U : State ι) (d : ι → ℚ) (hv : 0 < volume S) (hd : d ≠ 0)
    (hu : volume U ≤ volume (Central.advance S d) * (1 + (rate (Fintype.card ι) : ℝ) ^ 2 / 8)) :
    volume U ≤ volume S * (1 - (rate (Fintype.card ι) : ℝ) / 8) := by
  have hz := normalized _ (direction S d hv hd)
  have hp := (cut_volume _ hz).1
  have he : volume (Central.advance S d) =
      volume S * (cut (rate (Fintype.card ι)) (unit (d ᵥ* S.1))).det := by
    simp only [volume,Central.advance,prod,shape,Matrix.det_mul,abs_mul,abs_of_pos hp]
  obtain ⟨hs,ht,hk⟩ := rate_bounds (Fintype.card ι)
  apply hu.trans
  rw [he,cut_det _ _ hz,mul_assoc]
  exact mul_le_mul_of_nonneg_left (safe_decay _ hs ht hk) hv.le

end FlatnessBits.Rounded
