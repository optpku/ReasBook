/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallBoxInitial

namespace FlatnessBits.BallBox
open Columns FlatnessSupport BallGain Precision
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

noncomputable def share := 1 / (128 * cap A b ^ 3)
noncomputable def width := share A b * (mesh (cap A b) / 2)
def exponent := 15 + bits A b * 11

theorem budget : 0 < share A b ∧ share A b < 1 ∧ 1 < (1 - share A b)^n * gain n := by
  have hk : 0 < cap A b := by linarith [two A b]
  have hn : (n : ℝ) + 1 ≤ cap A b := by linarith [(dims A b).2]
  have hs : 0 < share A b := by unfold share; positivity
  have ht : share A b < 1 := by
    unfold share
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (show 1 ≤ cap A b by linarith [two A b]) (n := 3)]
  refine ⟨hs,ht,?_⟩
  have he : (n : ℝ) * share A b ≤ step n / 16 := by
    calc
      _ ≤ cap A b * share A b := mul_le_mul_of_nonneg_right (by linarith) hs.le
      _ = 1 / (128 * cap A b ^ 2) := by unfold share; field_simp
      _ ≤ 1 / (128 * ((n : ℝ) + 1) ^ 2) := by gcongr
      _ = step n / 16 := by unfold step; field_simp; ring
  have h := one_add_mul_le_pow (by linarith : -2 ≤ -share A b) n
  have hl : 1 - step n / 16 ≤ (1 - share A b)^n := by
    rw [sub_eq_add_neg (1 : ℝ) (share A b)]
    linarith
  have hp := (small n).1
  unfold gain
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hl (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right (BallGain.scale n).1 hp.le]

theorem width_eq : width A b = ((2 : ℝ) ^ exponent A b)⁻¹ := by
  unfold exponent
  rw [pow_add,pow_mul]
  unfold width share mesh cap
  ring

open Polynomial EncodingSize
theorem uniform : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    exponent U v ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := InitialCenter.uniform
  refine ⟨15 + (p.comp (X + X) + 2) * 11,?_⟩
  intro r d U v hc
  have h := (hp U v).trans (evalMono p (Nat.add_le_add_right (DirectionCharge.dimension U v hc)
    (rational_linear_system_encoding_size U v)))
  simp only [exponent,bits,eval_mul,eval_add,eval_ofNat,eval_comp,eval_X]
  omega

end FlatnessBits.BallBox
