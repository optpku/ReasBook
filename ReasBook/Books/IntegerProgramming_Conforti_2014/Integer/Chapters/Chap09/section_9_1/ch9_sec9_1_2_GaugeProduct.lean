/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LineComplete
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexTest

namespace FlatnessBits.GaugeProduct
open Binary BitRoutine RowArithmetic
attribute [local irreducible] CutFraction.normalize mul sub
variable {a b : BitRoutine} {s : Bits} {x y : ℚ} {n : ℕ}

def product (a b : BitRoutine) := CutFraction.normalize
  (mul (a.seq num) (b.seq num)) (mul (a.seq den) (b.seq den))

theorem times (ha : a.Emits s (rational x)) (hb : b.Emits s (rational y)) :
    (product a b).Emits s (rational (x*y)) := by
  have hx := x.den_pos
  have hy := y.den_pos
  have h := LineFraction.normalized (multiplied (chain ha (numerator _)) (chain hb (numerator _)))
    (multiplied (chain ha (denominator _)) (chain hb (denominator _))) (by positivity)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,← div_mul_div_comm,
    Rat.num_div_den,Rat.num_div_den] at h
  exact h

def difference (a b : BitRoutine) := CutDot.routine
  ![a,b] ![constInt 1,constInt (-1)]

theorem minus (ha : a.Emits s (rational x)) (hb : b.Emits s (rational y)) :
    (difference a b).Emits s (rational (x-y)) := by
  have h := CutDot.computes (s := s) ![a,b] ![constInt 1,constInt (-1)]
    ![x,y] ![(1 : ℤ),-1] (by intro i; fin_cases i <;> first | exact ha | exact hb)
    (by intro i; fin_cases i <;> first | exact constant 1 _ | exact constant (-1) _)
  rw [Fin.sum_univ_two] at h
  simpa [difference,sub_eq_add_neg] using h

def sum (f : Fin n → BitRoutine) := CutDot.routine f (fun _ => constInt 1)

theorem summed (f : Fin n → BitRoutine) (u : Fin n → ℚ)
    (h : ∀ i, (f i).Emits s (rational (u i))) : (sum f).Emits s (rational (∑ i, u i)) := by
  simpa only [sum,Int.cast_one,mul_one] using
    CutDot.computes f (fun _ => constInt 1) u (fun _ => 1) h (fun _ => constant 1 _)

def excess := (sub den num).seq ChildRestore.flag

theorem tested (x : ℚ) : excess.Emits (rational x) [decide (¬ x ≤ 1)] := by
  have h := chain (subtracted (denominator x) (numerator x)) (RowFilter.sign_bit _)
  have hd : 0 < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have he : (x.den : ℤ) - x.num < 0 ↔ ¬ x ≤ 1 := by
    rw [sub_neg,not_le]
    conv => rhs; rw [← Rat.num_div_den x,lt_div_iff₀ hd,one_mul]
    norm_cast
  simpa only [he] using h

end FlatnessBits.GaugeProduct
