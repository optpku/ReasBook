/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverOrder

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

open BallCut (Plane)
attribute [local irreducible] testUpper ask

def project := SharpChoice.choose testUpper (literal 0) cell
def collect := each (FieldOps.drop.seq InputAxis.height) project
def flatten := each InputAxis.height (together offset collect)
def normalCode := (ask.seq peek).seq flatten

variable (P : Plane n)
local notation "Q" => system (Prod.fst P) (Prod.fst (Prod.snd P))

theorem project_ok (i j : Fin n) :
    project.Emits (query j.val i.val Q) (rational (coeff P (i,some j))) := by
  have h := SharpChoice.taken (upper_ok i j Q) (constantQ 0 _)
    (SystemOffsets.matrix P.1 P.2.1 i j)
  by_cases hij : i < j <;> simpa [project,coeff,pack,mat,hij] using h

theorem collect_ok (i : Fin n) :
    collect.Emits (natural i.val ++ Q) (rationals (fun j => coeff P (i,some j))) := by
  rw [rationals, List.ofFn_eq_map, List.flatMap_map]
  exact each_spec (chain (skip _ _) (InputAxis.rows _ _)) _ (project_ok P i)

theorem flatten_ok : flatten.Emits Q (rationals (coeff P ∘ numbering n)) := by
  rw [order_bits]
  exact each_spec (InputAxis.rows _ _) _ (fun i =>
    concat (SystemOffsets.rhs P.1 P.2.1 i) (collect_ok P i))

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n))
local notation "V" => view A b S

theorem normal_ok : normalCode.Emits V (rationals (normalAt A b S.2 ∘ numbering n)) :=
  chain (chain (ask_ok A b S) (peeked _ _)) (flatten_ok _)

end FlatnessBits.Driver
