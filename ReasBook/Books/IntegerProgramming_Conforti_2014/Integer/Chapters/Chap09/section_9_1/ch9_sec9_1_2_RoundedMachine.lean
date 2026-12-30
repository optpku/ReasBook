/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedOutput

namespace FlatnessBits.Rounded
open Binary BitRoutine FieldOps RowArithmetic AxisCost Polynomial
attribute [local irreducible] CutFraction.normalize EndSigned.down RowArithmetic.mul BoxProgram.power

/-- One fixed program. The precision is a unary suffix of the input. -/
def tape (p : ℕ) (q : ℚ) := frame (rational q) ++ List.replicate p true

def factor := (FieldOps.drop.seq BoxProgram.power).seq num

theorem factor_ok (p : ℕ) (q : ℚ) : factor.Emits (tape p q) (integer ((2 : ℤ) ^ p)) := by
  have h := chain (dropped (rational q) _) (BoxProgram.power_spec p)
  have he : Int.ofNat (2 ^ p) = (2 : ℤ) ^ p := by simp
  rw [he] at h
  exact SharpInverse.integral h

def floorCode := EndSigned.down (RowArithmetic.mul (peek.seq num) factor) (peek.seq den)
def machine := CutFraction.normalize floorCode factor

theorem floor_ok (p : ℕ) (q : ℚ) : floorCode.Emits (tape p q) (integer ⌊q * 2 ^ p⌋) := by
  have h : peek.Emits (tape p q) (rational q) := peeked _ _
  have he := EndSigned.rounded (multiplied (chain h (numerator q)) (factor_ok p q))
    (chain h (denominator q)) (by exact_mod_cast q.den_pos)
  have hr : ((↑(q.num * (2 : ℤ) ^ p) : ℚ) / ↑(q.den : ℤ)) = q * 2 ^ p := by
    push_cast
    rw [mul_div_right_comm,Rat.num_div_den]
  rw [hr] at he
  exact he

theorem machine_ok (p : ℕ) (q : ℚ) : machine.Emits (tape p q) (rational (down p q)) := by
  rw [down,Rat.divInt_eq_div]
  exact LineFraction.normalized (floor_ok p q) (factor_ok p q) (by positivity)

end FlatnessBits.Rounded
