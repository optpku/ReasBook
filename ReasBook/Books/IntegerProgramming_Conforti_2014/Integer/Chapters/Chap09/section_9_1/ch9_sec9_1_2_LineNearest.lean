/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LineFraction

namespace FlatnessBits.LineNearest
open Binary BitRoutine RowArithmetic LineFraction
attribute [local irreducible] EndSigned.down twice RowDigit.add sub

def nearest := EndSigned.down (RowDigit.add (twice num) den) (twice den)

theorem evaluated (q : ℚ) :
    nearest.Emits (rational q) (integer (round q)) := by
  have hp : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have h := EndSigned.rounded (RowDigit.sum (doubled (numerator q)) (denominator q))
    (doubled (denominator q)) (by omega)
  have he : ((2*q.num + (q.den : ℤ) : ℤ) : ℚ) / ((2*(q.den : ℤ) : ℤ) : ℚ) =
      q + 1 / 2 := by
    push_cast
    calc
      _ = (q.num : ℚ) / q.den + 1 / 2 := by field_simp
      _ = _ := by rw [Rat.num_div_den]
  rw [he,← round_eq] at h
  exact h

def narrow := (sub (twice den) (num.seq EndSigned.absCode)).seq ChildRestore.flag

theorem compare (q : ℚ) :
    narrow.Emits (rational q) [decide (¬ |q| ≤ 2)] := by
  have h := chain (subtracted (doubled (denominator q))
    (chain (numerator q) (EndSigned.magnitude q.num))) (RowFilter.sign_bit _)
  have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have e : 2*(q.den : ℤ) - q.num.natAbs < 0 ↔ ¬ |q| ≤ 2 := by
    rw [sub_neg,Int.natCast_natAbs,not_le]
    conv => rhs; rw [← Rat.num_div_den q,abs_div,abs_of_pos hd,lt_div_iff₀ hd]
    norm_cast
  simpa only [e] using h

end FlatnessBits.LineNearest
