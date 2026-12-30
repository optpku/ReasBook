/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndChoice

namespace FlatnessBits.EndOrder
open IntegerRows IntegerElim EndRows EndChoice
variable {x y : Row 1} {u : Bool}

def sign (u : Bool) (r : Row 1) := if u then 0 < pivot r else pivot r < 0
def score (u : Bool) (r : Row 1) := if u then -ratio r else ratio r

theorem compared (hx : sign u x) (hy : sign u y) :
    smaller x y = true ↔ ratio y < ratio x := by
  rw [smaller,decide_eq_true_eq,ratio,ratio]
  change pivot x * y 0 - pivot y * x 0 < 0 ↔ _
  rw [sub_neg,mul_comm (pivot x),mul_comm (pivot y)]
  cases u
  · have ha : (pivot x : ℚ) < 0 := by exact_mod_cast (show pivot x < 0 from hx)
    have hb : (pivot y : ℚ) < 0 := by exact_mod_cast (show pivot y < 0 from hy)
    rw [div_lt_iff_of_neg hb,div_mul_eq_mul_div,div_lt_iff_of_neg ha]
    norm_cast
  · have ha : (0 : ℚ) < pivot x := by exact_mod_cast (show 0 < pivot x from hx)
    have hb : (0 : ℚ) < pivot y := by exact_mod_cast (show 0 < pivot y from hy)
    rw [div_lt_div_iff₀ hb ha]
    norm_cast

theorem best (hx : sign u x) (hy : sign u y) :
    score u x ≤ score u (pick u x y) ∧ score u y ≤ score u (pick u x y) := by
  have e := compared hx hy
  unfold pick
  cases h : smaller x y
  · have hl : ratio x ≤ ratio y := le_of_not_gt (fun he => by
      have := e.mpr he
      simp [h] at this)
    cases u <;> simp [score,prefer,hl]
  · have hl := (e.mp h).le
    cases u <;> simp [score,prefer,hl]

theorem member (u : Bool) (x y : Row 1) : pick u x y = x ∨ pick u x y = y := by
  unfold pick
  split <;> simp

theorem lower {xs : List (Row 1)} {r : Row 1} (h : r ∈ lows xs) : sign false r := by
  change pivot r < 0
  unfold lows pad at h
  split at h
  · rw [List.mem_singleton.mp h]; decide
  · exact of_decide_eq_true (List.mem_filter.mp h).2

theorem upper {xs : List (Row 1)} {r : Row 1} (h : r ∈ highs xs) : sign true r := by
  change 0 < pivot r
  unfold highs pad at h
  split at h
  · rw [List.mem_singleton.mp h]; decide
  · exact of_decide_eq_true (List.mem_filter.mp h).2

end FlatnessBits.EndOrder
