/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverAssemble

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

open Rounded (places step)
attribute [local irreducible] beforeTape

def focus (p : ℕ) (x : Bits) := frame (marks p) ++ x
def work := together ((FieldOps.drop.seq beforeTape).seq (wrap false)) peek
def moveCode := together ((FieldOps.drop.seq peek).seq (wrap false)) (work.seq UpdateCode.writeState)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n))
local notation "V" => view A b S

def afterStep (h : ℕ) := step h S (normalAt A b S.2)

theorem work_ok (p : ℕ) :
    work.Emits (focus p V) (UpdateCode.source (UpdateSize.rawInput A b S) p) :=
  concat (chain (chain (dropped _ _) (before_ok A b S)) (framed _)) (peeked _ _)

/-- Complete transition. The input carries no plane or precomputed normal. -/
theorem move_ok (h : ℕ) :
    moveCode.Emits (focus (places (dim n) h) V) (view A b (afterStep A b S h)) := by
  have ht := UpdateCode.next_ok (numbering n) S (normalAt A b S.2) h
  rw [dimension] at ht
  exact concat (chain (chain (dropped _ _) (peeked _ _)) (framed _))
    (chain (work_ok A b S _) ht)

end FlatnessBits.Driver
