/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverIndex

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

def base (S : State (Index n)) := UpdateCode.encode (numbering n) S
def view (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n)) :=
  frame (system A b) ++ base S

def breadth := (together peek FieldOps.drop).seq InputAxis.breadth
def dimensionInt := (peek.seq FieldOps.drop).seq signed
def rowStart := RowArithmetic.mul (successor (FieldOps.drop.seq dimensionInt)) signed
def position := RowDigit.add (successor signed) (FieldOps.drop.seq rowStart)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n))
local notation "V" => view A b S

theorem base_wide : n ≤ (base S).length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have hk : n+1 ≤ dim (n+1) := Nat.le_mul_of_pos_right _ (by omega)
    have hj : 0 < dim (n+1) := by omega
    have h := (SystemOffsets.width (UpdateCode.mat (numbering (n+1)) S)
      (S.2 ∘ numbering (n+1)) ⟨0,hj⟩).1
    unfold base UpdateCode.encode
    rw [SystemOffsets.layout, List.length_append]
    exact (hk.trans h).trans (Nat.le_add_left _ _)

theorem breadth_ok : breadth.Emits V (marks n) := by
  apply chain (concat (peeked (system A b) (base S)) (dropped _ _))
  rw [SystemOffsets.layout, List.append_assoc, List.append_assoc]
  exact chain (skip _ _) (InputAxis.read_count _ _ (by
    rw [List.length_append]
    exact (base_wide S).trans (Nat.le_add_left _ _)))

theorem dimension_ok : dimensionInt.Emits V (integer n) := by
  unfold dimensionInt
  apply chain (chain (peeked (system A b) (base S)) (show FieldOps.drop.Emits _ (natural n ++ SystemOffsets.body A b) from by
    rw [SystemOffsets.layout, List.append_assoc]
    exact skip _ _))
  exact signed_ok _ _

theorem rowStart_ok (i : Fin n) :
    rowStart.Emits (natural i.val ++ V) (integer (addressOf i none).val) := by
  rw [first, Nat.cast_mul]
  exact RowArithmetic.multiplied (inc (chain (skip _ _) (dimension_ok A b S))) (signed_ok _ _)

theorem position_ok (i j : Fin n) :
    position.Emits (query j.val i.val V) (integer (addressOf i (some j)).val) := by
  rw [later, Nat.cast_add, ← first i]
  exact RowDigit.sum (inc (signed_ok _ _)) (chain (skip _ _) (rowStart_ok A b S i))

end FlatnessBits.Driver
