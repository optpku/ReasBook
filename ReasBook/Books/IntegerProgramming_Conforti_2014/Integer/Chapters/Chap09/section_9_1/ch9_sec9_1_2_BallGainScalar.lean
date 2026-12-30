/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallCutCost

/-! A quantitative determinant tolerance for the factor n+1.
The scalar inequalities are stated without a nonzero slack requirement. -/
namespace FlatnessBits.BallGain
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ}

noncomputable def step (n : ℕ) : ℝ := 1 / (8 * (n + 1 : ℝ) ^ 2)
noncomputable def shift (n : ℕ) : ℝ := ((n : ℝ) - 1 / 2) * step n
noncomputable def side (n : ℕ) : ℝ := 1 - step n
noncomputable def gain (n : ℕ) : ℝ := 1 + step n / 4

theorem small (n : ℕ) : 0 < step n ∧ (n + 1 : ℝ) ^ 2 * step n = 1 / 8 := by
  unfold step
  exact ⟨by positivity,by field_simp⟩

theorem scale (n : ℕ) : step n ≤ 1 / 8 ∧ (n : ℝ) * step n ≤ 1 / 8 := by
  obtain ⟨h,e⟩ := small n
  have hn : (0 : ℝ) ≤ n := by positivity
  constructor
  · rw [← e]
    exact le_mul_of_one_le_left h.le (by nlinarith)
  · rw [← e]
    exact mul_le_mul_of_nonneg_right (by nlinarith) h.le

theorem bounds (hn : 0 < n) : 0 < side n ∧ side n ≤ 1 ∧ 0 ≤ shift n ∧
    shift n ≤ 1 ∧ 2 * shift n ≤ (n : ℝ) * (1 - side n ^ 2) := by
  obtain ⟨h,_⟩ := small n
  obtain ⟨h1,h2⟩ := scale n
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold side shift
  refine ⟨by linarith,by linarith,mul_nonneg (by linarith) h.le,by linarith,?_⟩
  linarith only [mul_le_mul_of_nonneg_right (show (n : ℝ) * step n ≤ 1 by linarith) h.le]

theorem slab {s p : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (hl : -s ≤ p)
    (hu : (n + 1 : ℝ) * p ≤ s) :
    0 ≤ s - shift n * p ∧
    side n ^ 2 * s ^ 2 + ((1 + shift n) ^ 2 - side n ^ 2) * p ^ 2 ≤
      (s - shift n * p) ^ 2 := by
  obtain ⟨hb,hb',hd,hd',he⟩ := bounds hn
  have hp : p ≤ s := by
    rcases le_total p 0 with h|h
    · exact h.trans hs
    · exact (le_mul_of_one_le_left h (by simp : (1:ℝ) ≤ n + 1)).trans hu
  have hf : 0 ≤ 1 - side n ^ 2 := by nlinarith
  constructor
  · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hp hd).trans
      (mul_le_of_le_one_left hs hd'))
  have h : 2 * shift n * p ≤ (1 - side n ^ 2) * (s - p) := by
    rcases le_total p 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans
        (mul_nonneg hf (sub_nonneg.mpr hp))
    · apply (mul_le_mul_of_nonneg_right he h).trans
      rw [mul_comm (n : ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hf
  linarith only [mul_nonneg (show 0 ≤ s + p by linarith) (sub_nonneg.mpr h)]

theorem increase (hn : 0 < n) :
    gain n ≤ side n ^ n * (1 + (shift n + step n) / side n) := by
  obtain ⟨hb,hb',hd,_,_⟩ := bounds hn
  obtain ⟨h,e⟩ := small n
  obtain ⟨h1,h2⟩ := scale n
  have hb0 : 1 - (n : ℝ) * step n ≤ side n ^ n := by
    simpa [sub_eq_add_neg,side] using
      one_add_mul_le_pow (by linarith : -2 ≤ -step n) n
  have hc : shift n + step n ≤ (shift n + step n) / side n :=
    (le_div_iff₀ hb).mpr (mul_le_of_le_one_right (by positivity) hb')
  have h3 : (n : ℝ) * (shift n + step n) ≤ 1 / 8 := by
    rw [← e]
    unfold shift
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) h.le]
  calc
    _ ≤ (1 - (n : ℝ) * step n) * (1 + (shift n + step n)) := by
      unfold gain
      unfold shift at h3 ⊢
      linarith only [h,mul_le_mul_of_nonneg_right h3 h.le]
    _ ≤ _ := mul_le_mul hb0 (by linarith) (by positivity) (by positivity)

end FlatnessBits.BallGain
