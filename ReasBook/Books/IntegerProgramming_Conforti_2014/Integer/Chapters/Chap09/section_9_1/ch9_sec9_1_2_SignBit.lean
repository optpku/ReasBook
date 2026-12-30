/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitRestore

/-! Nonnegativity of a signed word. The final pop reads the empty stack,
then the machine emits the verdict and halts. -/
namespace FlatnessBits.SignBit
open Binary

def code : Program :=
  [.pop false 2 0 1, .pop false 3 0 1, .emit true 4, .emit false 4, .halt]

private def state (p : Bool) (xs : Bits) : Config :=
  { pc := if p then 1 else 0, left := xs }

private theorem step (p b : Bool) (xs : Bits) (k : ℕ) :
    execute code (k+1) (state p (b :: xs)) =
      (do
        let t ← execute code k (state b xs)
        return (t.1, t.2+1)) := by
  cases p <;> cases b <;> simp [execute,code,state,advance]

private theorem sign (p b : Bool) (xs : Bits) :
    execute code ((b :: xs).length+3) (state p (b :: xs)) =
      some ([decide (0 ≤ decode (b :: xs))], (b :: xs).length+3) := by
  induction xs generalizing p b with
  | nil => cases p <;> cases b <;> decide
  | cons c cs ih =>
    have eq : (0 ≤ decode (b :: c :: cs)) ↔ 0 ≤ decode (c :: cs) := by
      rw [decode]
      cases b <;> simp only [List.isEmpty_cons, Bool.false_eq_true,
        if_false, if_true] <;> omega
    rw [show (b :: c :: cs).length+3 = (c :: cs).length+3+1 by simp,
      step, ih]
    simp [eq]

def test (xs : Bits) := run code xs (xs.length+3)

theorem test_word (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    test (word w z) = some ([decide (0 ≤ z)], w+3) := by
  cases w with
  | zero => simp [EncodingSize.integer_eq] at h
  | succ k =>
    have hd := decode_word (k+1) z h
    have hg : test (word (k+1) z) =
        some ([decide (0 ≤ decode (word (k+1) z))], (word (k+1) z).length+3) :=
      sign false (low z) (word k (z/2))
    rwa [hd,word_length] at hg

end FlatnessBits.SignBit
