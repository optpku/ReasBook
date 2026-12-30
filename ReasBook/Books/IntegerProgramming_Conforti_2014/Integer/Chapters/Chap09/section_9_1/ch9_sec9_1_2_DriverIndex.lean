/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateJoint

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

def addressOf (i : Fin n) (j : Option (Fin n)) := (numbering n).symm (i,j)

theorem first (i : Fin n) : (addressOf i none).val = (n + 1) * i.val := by
  change ((finSuccEquiv n).symm none).val + (n + 1) * i.val = _
  simp

theorem later (i j : Fin n) :
    (addressOf i (some j)).val = (j.val + 1) + (n + 1) * i.val := by
  change ((finSuccEquiv n).symm (some j)).val + (n + 1) * i.val = _
  simp

def signed := FieldBranch.tag false (peek.seq (wrap false))

theorem signed_ok (k : ℕ) (s : Bits) :
    signed.Emits (natural k ++ s) (integer k) := by
  have h := FieldBranch.tagged false (chain (peeked k.bits s) (framed _))
  rw [← FramePair.natural_frame] at h
  simpa [signed,integer] using h

def successor (p : BitRoutine) := RowDigit.add p (RowArithmetic.constInt 1)

theorem inc {p : BitRoutine} {s : Bits} {a : ℕ} (h : p.Emits s (integer a)) :
    (successor p).Emits s (integer (↑(a+1 : ℕ))) := by
  rw [Nat.cast_add, Nat.cast_one]
  exact RowDigit.sum h (RowArithmetic.constant _ _)

def testUpper := (RowArithmetic.sub (FieldOps.drop.seq signed) signed).seq ChildRestore.flag

theorem upper_ok (i j : Fin n) (s : Bits) :
    testUpper.Emits (query j.val i.val s) [decide (i < j)] := by
  have h := chain (RowArithmetic.subtracted (chain (skip j.val _) (signed_ok i.val s))
    (signed_ok j.val _)) (RowFilter.sign_bit _)
  simpa only [testUpper, query, sub_neg, Int.ofNat_lt, Fin.lt_def] using h

end FlatnessBits.Driver
