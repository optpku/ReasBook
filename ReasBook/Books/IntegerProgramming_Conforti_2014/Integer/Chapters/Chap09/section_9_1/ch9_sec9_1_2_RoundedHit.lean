/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedPath

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]

theorem forced_hit (ask : (ι → ℚ) → (ι → ℚ)) (P : (ι → ℚ) → Prop)
    (w : ι → ℝ) (q b : ℕ) (r : ℝ)
    (hw : ∀ i, |w i| + ((2 : ℝ) ^ b)⁻¹ ≤ r)
    (hq : (Fintype.card ι : ℝ) * r ≤ 2 ^ q)
    (h : Separates ask P w (((2 : ℝ) ^ b)⁻¹)) :
    ∃ z ∈ path b ask (rounds (Fintype.card ι) q b) (initial ι q), P z := by
  by_contra! hn
  have he := (start (ι := ι) q).1
  obtain ⟨T,ht,hp,hu⟩ := residual b ask P w h _ _
    (initial_box q w _ r hw hq) (by rw [he]; positivity) hn
  rw [he] at hu
  have hf := lower (grid_pos b) ht hp
  unfold grid at hf
  rw [inv_inv] at hf
  apply (exhausted (Fintype.card ι) q b).not_ge
  exact hf.trans (mul_le_mul_of_nonneg_right hu (by positivity))

end FlatnessBits.Rounded
