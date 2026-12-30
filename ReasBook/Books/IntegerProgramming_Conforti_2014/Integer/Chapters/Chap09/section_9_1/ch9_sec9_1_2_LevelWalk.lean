/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndRange

namespace FlatnessBits.LevelWalk
open Binary BitRoutine FieldOps GraphJoin RowArithmetic
open FieldBranch (branch tag selected tagged)
open DescentPacket (wrap framed)
open MatrixCommit (copyBits copy_spec)
attribute [local irreducible] sub RowDigit.add

def field (i : ℤ) := frame (integer i)
def state (i b : ℤ) (xs : Bits) := field i ++ (field b ++ xs)
def packet (a b : ℤ) := frame (integer a) ++ integer b
def init := (wrap false).tail
def inc := (RowDigit.add peek (constInt 1)).seq (wrap false)
def write := together inc (together drop (peek.seq (wrap false)))
def stop := (sub (drop.seq peek) peek).seq ChildRestore.flag
def body := (together stop copyBits).seq
  (branch (tag true write) (tag false (drop.seq drop)))

theorem start (a b : ℤ) : init.Emits (packet a b) (state a b []) := by
  unfold state field
  rw [List.append_nil]
  exact second _ (framed _)

theorem checked (i b : ℤ) (xs : Bits) :
    stop.Emits (state i b xs) [decide (b < i)] := by
  have e := chain (subtracted (chain (dropped (integer i) (field b ++ xs))
    (peeked (integer b) xs)) (peeked (integer i) (field b ++ xs))) (RowFilter.sign_bit _)
  simpa only [sub_neg,stop] using e

theorem step (i b : ℤ) (xs : Bits) (h : i ≤ b) :
    body.Emits (state i b xs) (true :: state (i+1) b (xs ++ field i)) := by
  have he := checked i b xs
  rw [decide_eq_false (not_lt.mpr h)] at he
  refine chain (concat he (copy_spec _)) (selected _ _ false (tagged true ?_))
  have get := peeked (integer i) (field b ++ xs)
  unfold state
  rw [← List.append_assoc (field b)]
  exact concat (chain (RowDigit.sum get (constant 1 _)) (framed _))
    (concat (dropped _ _) (chain get (framed _)))

theorem done (i b : ℤ) (xs : Bits) (h : b < i) :
    body.Emits (state i b xs) (false :: xs) := by
  have he := checked i b xs
  rw [decide_eq_true h] at he
  exact chain (concat he (copy_spec _)) (selected _ _ true
    (tagged false (chain (dropped _ _) (dropped _ _))))

def data (a : ℤ) (k : ℕ) := (List.range k).flatMap (fun j : ℕ => field (a+(j : ℤ)))
theorem next (a : ℤ) (k : ℕ) : data a (k+1) = data a k ++ field (a+k) := by
  simp [data,List.range_succ]

end FlatnessBits.LevelWalk
