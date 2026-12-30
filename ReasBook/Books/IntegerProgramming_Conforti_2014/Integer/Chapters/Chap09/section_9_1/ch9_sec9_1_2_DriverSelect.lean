/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverMerit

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

open FieldBranch (selected tagged branch)
attribute [local irreducible] DriverProduct.routine AxisInner.testRows TrialBits.le
  BallObjective.diagCode GaugeProduct.difference

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)


attribute [local irreducible] grade

def pool (u : Space n ℚ) (xs : List (Space n ℚ)) :=
  frame (Central.input A b u) ++ xs.flatMap item
def fresh := together ((peek.seq peek).seq (wrap false)) (FieldOps.drop.seq peek)
def select := SharpChoice.choose (TrialBits.le (peek.seq grade) (fresh.seq grade)) fresh peek
def updatePool := RowDigit.combine select (FieldOps.drop.seq FieldOps.drop)
def pickBody := PortBatch.guard.seq (branch (FieldBranch.tag false peek)
  (FieldBranch.tag true updatePool))

variable (u v : Space n ℚ) (xs : List (Space n ℚ))
local notation "P" => pool A b u (v :: xs)

theorem fresh_ok : fresh.Emits P (Central.input A b v) :=
  concat (chain (chain (peeked _ _) (peeked _ _)) (framed _))
    (chain (dropped _ _) (peeked _ _))

theorem select_ok : select.Emits P (Central.input A b (Central.choose A b u v)) := by
  have hu : peek.Emits P (Central.input A b u) := peeked _ _
  have hv := fresh_ok A b u v xs
  have ht := TrialBits.compare (chain hu (grade_ok A b u)) (chain hv (grade_ok A b v))
  have h := SharpChoice.taken ht hv hu
  by_cases e : merit A b u ≤ merit A b v <;> simpa [select,Central.choose,e] using h

theorem pick_next : pickBody.Emits P (true :: pool A b (Central.choose A b u v) xs) := by
  have h := PortBatch.checked (Central.input A b u) ((v :: xs).flatMap item)
  have e : (!((v :: xs).flatMap item).isEmpty) = true := by
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff, ne_eq]
    intro he
    have hlen := congrArg List.length he
    simp only [List.flatMap_cons, item, List.length_append, SystemFrames.frame_length,
      List.length_nil] at hlen
    omega
  rw [e] at h
  refine chain h (selected _ _ true (tagged true ?_))
  exact concat (chain (select_ok A b u v xs) (framed _)) (chain (dropped _ _) (dropped _ _))

theorem pick_done : pickBody.Emits (pool A b u []) (false :: Central.input A b u) :=
  chain (PortBatch.checked _ []) (selected _ _ false (tagged false (peeked _ _)))

end FlatnessBits.Driver
