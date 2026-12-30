/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutProject
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EllipsoidLine

namespace FlatnessBits.LineFraction
open Binary BitRoutine RowArithmetic
attribute [local irreducible] CutFraction.normalize mul RowDigit.add sub
variable {a b c d : BitRoutine} {s : Bits} {i j k l : ℤ}

theorem normalized (ha : a.Emits s (integer i)) (hb : b.Emits s (integer j)) (hj : 0 < j) :
    (CutFraction.normalize a b).Emits s (rational ((i : ℚ) / j)) := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, j = (r : ℤ) := ⟨j.toNat,by omega⟩
  rw [Int.cast_natCast]
  exact CutFraction.reduced ha hb (by omega)

def twice (a : BitRoutine) := mul (constInt 2) a

theorem doubled (ha : a.Emits s (integer i)) :
    (twice a).Emits s (integer (2*i)) := multiplied (constant 2 _) ha

def shape (a b c d : BitRoutine) :=
  CutFraction.normalize (twice (mul b d)) (sub (mul c b) (mul a d))

def middle (a b c d : BitRoutine) :=
  CutFraction.normalize (RowDigit.add (mul a d) (mul c b)) (twice (mul b d))

theorem midpoint (ha : a.Emits s (integer i)) (hb : b.Emits s (integer j))
    (hc : c.Emits s (integer k)) (hd : d.Emits s (integer l))
    (hj : 0 < j) (hl : 0 < l) :
    (middle a b c d).Emits s (rational (((i : ℚ) / j + (k : ℚ) / l) / 2)) := by
  have h := normalized (RowDigit.sum (multiplied ha hd) (multiplied hc hb))
    (doubled (multiplied hb hd)) (by positivity)
  have e : ((i*l+k*j : ℤ) : ℚ) / ((2*(j*l) : ℤ) : ℚ) =
      ((i : ℚ) / j + (k : ℚ) / l) / 2 := by
    push_cast
    field_simp
  rw [e] at h
  exact h

theorem inverse_radius (ha : a.Emits s (integer i)) (hb : b.Emits s (integer j))
    (hc : c.Emits s (integer k)) (hd : d.Emits s (integer l))
    (hj : 0 < j) (hl : 0 < l) (h : (i : ℚ) / j < (k : ℚ) / l) :
    (shape a b c d).Emits s (rational (2 * ((k : ℚ) / l - (i : ℚ) / j)⁻¹)) := by
  have hp : 0 < k*j-i*l := sub_pos.mpr (by
    have e := (div_lt_div_iff₀ (by positivity : (0 : ℚ) < j) (by positivity : (0 : ℚ) < l)).mp h
    exact_mod_cast e)
  have u := normalized (doubled (multiplied hb hd))
    (subtracted (multiplied hc hb) (multiplied ha hd)) hp
  have e : ((2*(j*l) : ℤ) : ℚ) / ((k*j-i*l : ℤ) : ℚ) =
      2 * ((k : ℚ) / l - (i : ℚ) / j)⁻¹ := by
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity),inv_div,mul_div_assoc',mul_comm (l : ℚ),mul_comm (l : ℚ) (i : ℚ)]
  rw [e] at u
  exact u

end FlatnessBits.LineFraction
