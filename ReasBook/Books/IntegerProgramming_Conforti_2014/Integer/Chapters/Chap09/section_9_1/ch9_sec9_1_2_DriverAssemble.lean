/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverNormal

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

attribute [local irreducible] normalCode
def stripVector := together (together copyCount copyCount)
    (each InputAxis.height (each (FieldOps.drop.seq InputAxis.height) cell))
  where copyCount := InputAxis.height.seq InputAxis.binary

def beforeTape := together (FieldOps.drop.seq (wrap false))
  (together (FieldOps.drop.seq stripVector) normalCode)

theorem strip_ok (M : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) :
    stripVector.Emits (system M x) (natural n ++ natural n ++
      (List.ofFn (fun i => M i)).flatMap rationals) := by
  have hn := InputAxis.rows M x
  have hh := chain hn (InputAxis.encoded n)
  have hl (i : Fin n) : (each (FieldOps.drop.seq InputAxis.height) cell).Emits
      (natural i.val ++ system M x) (rationals (M i)) := by
    rw [rationals, List.ofFn_eq_map, List.flatMap_map]
    exact each_spec (chain (skip _ _) hn) _ (SystemOffsets.matrix M x i)
  rw [List.ofFn_eq_map, List.flatMap_map]
  exact concat (concat hh hh) (each_spec hn _ hl)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (S : State (Index n))
local notation "V" => view A b S

theorem before_ok : beforeTape.Emits V (UpdateSize.rawInput A b S) :=
  concat (chain (dropped _ _) (framed _))
    (concat (chain (dropped _ _) (strip_ok (UpdateCode.mat (numbering n) S) (S.2 ∘ numbering n)))
      (normal_ok A b S))

end FlatnessBits.Driver
