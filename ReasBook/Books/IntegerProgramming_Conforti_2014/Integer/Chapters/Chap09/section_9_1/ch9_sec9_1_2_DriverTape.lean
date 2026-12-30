/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverMove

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

open Rounded (places)
open FieldBranch (branch tagged selected)
attribute [local irreducible] moveCode candidate

def tape (h j : ℕ) (acc : Bits) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (S : State (Index n)) :=
  frame (marks j) ++ (frame (focus (places (dim n) h) (view A b S)) ++ acc)
def item (z : Space n ℚ) := frame (system (mat z) (vec z))
def current := FieldOps.drop.seq peek
def past := FieldOps.drop.seq FieldOps.drop
def tick := together (peek.seq (wrap false)) moveCode
def record := (current.seq (FieldOps.drop.seq candidate)).seq (wrap false)
def dec := peek.seq ChildRestore.strip
def next := together (dec.seq (wrap false))
  (together ((current.seq tick).seq (wrap false)) (together past record))
def guard := together (peek.seq PortBatch.test) copyBits
def body := guard.seq (branch (FieldBranch.tag false past) (FieldBranch.tag true next))

variable (h j : ℕ) (acc : Bits)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n))
local notation "V" => view A b S

local notation "G" => tape h j acc A b S

theorem current_ok : current.Emits G (focus (places (dim n) h) V) :=
  chain (dropped _ _) (peeked _ _)

theorem past_ok : past.Emits G acc := chain (dropped _ _) (dropped _ _)

theorem record_ok : record.Emits G (item S.2) :=
  chain (chain (current_ok h j acc A b S) (chain (dropped _ _) (candidate_ok A b S))) (framed _)

theorem dec_ok : dec.Emits (tape h (j+1) acc A b S) (marks j) := by
  apply chain (peeked (marks (j+1)) _)
  unfold marks
  rw [List.replicate_succ]
  exact selected _ _ true (copy_spec _)

theorem tick_ok :
    tick.Emits (focus (places (dim n) h) V)
      (focus (places (dim n) h) (view A b (afterStep A b S h))) :=
  concat (chain (peeked _ _) (framed _)) (move_ok A b S h)

theorem guarded : guard.Emits G ((!(marks j).isEmpty) :: G) :=
  concat (chain (peeked _ _) (PortBatch.tested _)) (copy_spec _)

theorem more : body.Emits (tape h (j+1) acc A b S)
    (true :: tape h j (acc ++ item S.2) A b (afterStep A b S h)) := by
  have ht := guarded h (j+1) acc A b S
  rw [show (!(marks (j+1)).isEmpty) = true by simp [marks]] at ht
  refine chain ht (selected _ _ true (tagged true ?_))
  exact concat (chain (dec_ok h j acc A b S) (framed _))
    (concat (chain (chain (current_ok _ _ _ _ _ _) (tick_ok _ _ _ _)) (framed _))
      (concat (past_ok _ _ _ _ _ _) (record_ok _ _ _ _ _ _)))

theorem done : body.Emits (tape h 0 acc A b S) (false :: acc) :=
  chain (guarded h 0 acc A b S) (selected _ _ false (tagged false (past_ok _ _ _ _ _ _)))

end FlatnessBits.Driver
