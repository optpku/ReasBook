/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowInspect

namespace FlatnessBits.EndChoice
open Binary IntegerRows IntegerElim EndRows ScaledInequality
open BitRoutine FieldOps GraphJoin EndTape
open FieldBranch (branch tag selected tagged)
attribute [local irreducible] RowCombine.pair RowCombine.atField
open MatrixCommit (copyBits copy_spec)

def smaller (x y : Row 1) := decide (combine x y 0 < 0)
def prefer (upper b : Bool) := if upper then b else !b
def pick (upper : Bool) (x y : Row 1) :=
  if prefer upper (smaller x y) then y else x

def test := (BitRoutine.tail peek).seq ((RowCombine.pair 0).seq
  (peek.seq EndMachine.negative))
def skipSecond := BitRoutine.tail drop
def merge (upper : Bool) := (together test copyBits).seq
  (branch (if upper then skipSecond else drop) (if upper then drop else skipSecond))

theorem checked (x y : Row 1) (ys : List (Row 1)) :
    test.Emits (tape (x::y::ys)) [smaller x y] := by
  have h := second (fields x) (peeked (fields y) (tape ys))
  have a := peeked (fields (combine x y)) []
  rw [List.append_nil] at a
  have hneg : EndMachine.negative.Emits (fields (combine x y)) [smaller x y] :=
    chain (RowCombine.got (combine x y) 0) (RowFilter.sign_bit _)
  unfold test
  exact chain h (chain (RowCombine.paired x y) (chain a hneg))

theorem merged (upper : Bool) (x y : Row 1) (ys : List (Row 1)) :
    (merge upper).Emits (tape (x::y::ys)) (tape (pick upper x y::ys)) := by
  have h₁ : skipSecond.Emits (tape (x::y::ys)) (tape (x::ys)) :=
    second (fields x) (dropped (fields y) (tape ys))
  have h₂ : drop.Emits (tape (x::y::ys)) (tape (y::ys)) :=
    dropped (fields x) (tape (y::ys))
  refine chain (concat (checked x y ys) (copy_spec _)) ?_
  unfold pick
  cases upper <;> cases smaller x y
  · exact selected _ _ false h₂
  · exact selected _ _ true h₁
  · exact selected _ _ false h₁
  · exact selected _ _ true h₂

def body (upper : Bool) := (together (drop.seq PortBatch.test) copyBits).seq
  (branch (tag false copyBits) (tag true (merge upper)))

theorem sent (upper : Bool) (x y : Row 1) (ys : List (Row 1)) :
    (body upper).Emits (tape (x::y::ys)) (true :: tape (pick upper x y::ys)) := by
  have h := chain (dropped (fields x) (tape (y::ys))) (PortBatch.tested _)
  have he : (tape (y::ys)).isEmpty = false := by
    simp only [tape,RowProduct.items,List.flatMap_cons,Function.comp_apply]
    cases fields y <;> rfl
  rw [he] at h
  exact chain (concat h (copy_spec _)) (selected _ _ true (tagged true (merged _ _ _ _)))

theorem closed (upper : Bool) (x : Row 1) :
    (body upper).Emits (tape [x]) (false :: frame (fields x)) := by
  have h := chain (dropped (fields x) []) (PortBatch.tested _)
  have he : tape [x] = frame (fields x) ++ [] := rfl
  rw [he]
  apply chain (concat h (copy_spec _))
  rw [List.append_nil]
  exact selected _ _ false (tagged false (copy_spec _))

end FlatnessBits.EndChoice
