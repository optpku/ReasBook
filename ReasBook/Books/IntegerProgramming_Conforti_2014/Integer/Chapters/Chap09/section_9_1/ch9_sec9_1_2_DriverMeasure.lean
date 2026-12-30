/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverLoop

namespace FlatnessBits.Driver
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open BallSpace BallGain BallBox Central
open UpdateSize (numbering)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose RowArithmetic.mul RowArithmetic.sub
  RowDigit.add FieldOffset.cell FieldOffset.offset AxisVisit.each BallObjective.oracle
  UpdateCode.writeState

variable {m n : ℕ}

def lengthCode := BinaryClock.compile [0,1]
theorem length_ok (x : Bits) : lengthCode.Emits x (marks x.length) := by
  have h := BinaryClock.generates [0,1] x
  simp only [ClockDigits.value, mul_zero, zero_add, mul_one, add_zero] at h
  exact h

def word := peek.seq lengthCode
def plus (a b : BitRoutine) := together a b

theorem add_ok {u v : ℕ} {s : Bits} {a b : BitRoutine}
    (ha : a.Emits s (marks u)) (hb : b.Emits s (marks v)) :
    (plus a b).Emits s (marks (u+v)) := by
  rw [QueueCount.plus]
  exact concat ha hb

theorem word_ok (k : ℕ) (s : Bits) : word.Emits (natural k ++ s) (marks k.size) := by
  have h := chain (peeked k.bits s) (length_ok _)
  rw [← FramePair.natural_frame, Nat.size_eq_bits_len] at h
  exact h

def scalarSize := ChildRestore.strip.seq (FieldBranch.tag true
  (plus word (FieldOps.drop.seq word)))

theorem scalar_ok (q : ℚ) :
    scalarSize.Emits (rational q) (marks (EncodingSize.rational q)) := by
  rw [rational, integer, List.cons_append, EncodingSize.rational_eq, QueueCount.succ]
  unfold scalarSize ChildRestore.strip
  refine chain (FieldBranch.selected copyBits copyBits (decide (q.num < 0))
    (by simp only [ite_self]; exact copy_spec (natural q.num.natAbs ++ natural q.den))) ?_
  apply FieldBranch.tagged
  apply add_ok (word_ok _ _)
  refine chain (skip _ _) ?_
  simpa using word_ok q.den []

end FlatnessBits.Driver
