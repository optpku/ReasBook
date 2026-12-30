/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverRead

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

attribute [local irreducible] coord lower breadth
def widthCode := breadth.seq InputAxis.binary
def line := each (FieldOps.drop.seq breadth) lower
def candidate := together (together (together widthCode widthCode) (each breadth line))
  (each breadth coord)
def question := together (peek.seq (wrap false)) candidate
def ask := question.seq BallObjective.oracle

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n))
local notation "V" => view A b S

theorem line_ok (i : Fin n) :
    line.Emits (natural i.val ++ V) (rationals (mat S.2 i)) := by
  rw [rationals, List.ofFn_eq_map, List.flatMap_map]
  exact each_spec (chain (skip _ _) (breadth_ok A b S)) _ (lower_ok A b S i)

theorem candidate_ok :
    candidate.Emits V (system (mat S.2) (vec S.2)) := by
  have hn := breadth_ok A b S
  have hh := chain hn (InputAxis.encoded n)
  have hv : (each breadth coord).Emits V (rationals (vec S.2)) := by
    rw [rationals, List.ofFn_eq_map, List.flatMap_map]
    exact each_spec hn _ (coord_ok A b S)
  conv => rhs; rw [system, List.ofFn_eq_map, List.flatMap_map]
  exact concat (concat (concat hh hh) (each_spec hn _ (line_ok A b S))) hv

theorem question_ok : question.Emits V (Central.input A b S.2) :=
  concat (chain (peeked _ _) (framed _)) (candidate_ok A b S)

theorem ask_ok : ask.Emits V (Central.plane A b S.2) :=
  chain (question_ok A b S) (BallObjective.oracle_ok _ _ _ _)

end FlatnessBits.Driver
