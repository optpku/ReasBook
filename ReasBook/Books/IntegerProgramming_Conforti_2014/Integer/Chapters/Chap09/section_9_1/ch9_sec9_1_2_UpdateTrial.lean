/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateCharge

namespace FlatnessBits.UpdateRoot
open Binary BitRoutine GraphJoin FieldBranch FieldOps RowArithmetic
open DescentPacket (wrap framed)
open MatrixCommit (copyBits copy_spec)

/-- Current lower bound, radicand and remaining binary positions. -/
def state (n a w : ℕ) :=
  frame (integer a) ++ (frame (integer n) ++ List.replicate w true)

def rest := FieldOps.drop.seq FieldOps.drop
def arg := FieldOps.drop.seq peek
def tailMarks := rest.seq ChildRestore.strip
def unitCode := (tailMarks.seq BoxProgram.power).seq num
def trial := RowDigit.add peek unitCode
def check := (RowArithmetic.sub arg (RowArithmetic.mul trial trial)).seq ChildRestore.flag
def select := SharpChoice.choose check peek trial

attribute [local irreducible] RowArithmetic.mul RowArithmetic.sub RowDigit.add BoxProgram.power

theorem arg_ok (n a w : ℕ) : arg.Emits (state n a w) (integer n) :=
  chain (dropped _ _) (peeked _ _)

theorem remaining (n a w : ℕ) : rest.Emits (state n a w) (List.replicate w true) :=
  chain (dropped _ _) (dropped _ _)

theorem pop (n a w : ℕ) : tailMarks.Emits (state n a (w + 1)) (List.replicate w true) := by
  have h := remaining n a (w + 1)
  rw [List.replicate_succ] at h
  exact chain h (selected _ _ true (copy_spec _))

theorem unit_ok (n a w : ℕ) : unitCode.Emits (state n a (w + 1)) (integer (2 ^ w)) := by
  have h := chain (pop n a w) (BoxProgram.power_spec w)
  rw [show Int.ofNat (2 ^ w) = (2 : ℤ) ^ w by simp] at h
  exact SharpInverse.integral h

theorem trial_ok (n a w : ℕ) : trial.Emits (state n a (w + 1)) (integer (↑(a + 2 ^ w : ℕ))) := by
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  exact RowDigit.sum (peeked _ _) (unit_ok n a w)

def improve (n a w : ℕ) :=
  let t := a + 2 ^ w
  if n < t * t then a else t

theorem select_ok (n a w : ℕ) : select.Emits (state n a (w + 1)) (integer (improve n a w)) := by
  let t := a + 2 ^ w
  have h := trial_ok n a w
  have hc := chain (subtracted (arg_ok n a (w + 1)) (multiplied h h)) (RowFilter.sign_bit _)
  have he : ((n : ℤ) - t * t < 0) ↔ n < t * t := by
    rw [sub_neg]
    exact_mod_cast Iff.rfl
  have ha : peek.Emits (state n a (w + 1)) (integer a) := peeked _ _
  have hh := SharpChoice.taken hc ha h
  unfold t at he
  simpa only [select,he,decide_eq_true_eq,improve,apply_ite] using hh

end FlatnessBits.UpdateRoot
