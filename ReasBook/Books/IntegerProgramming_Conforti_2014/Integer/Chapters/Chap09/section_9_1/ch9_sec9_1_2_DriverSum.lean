/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverMeasure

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

open FlatnessSupport
attribute [local irreducible] scalarSize

theorem sum_ok {s : Bits} {c f : BitRoutine} (hc : c.Emits s (marks n)) (z : Fin n → ℕ)
    (hf : ∀ i : Fin n, f.Emits (natural i.val ++ s) (marks (z i))) :
    (each c f).Emits s (marks (∑ i, z i)) := by
  have h (xs : List (Fin n)) : (xs.flatMap (fun i => marks (z i))) = marks (xs.map z).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons, QueueCount.plus]
  have he := each_spec hc (fun i => marks (z i)) hf
  rw [h, ← List.ofFn_eq_map, Fin.sum_ofFn] at he
  exact he

def rowSize := each (FieldOps.drop.seq InputAxis.breadth) (cell.seq scalarSize)
def systemSize := plus (each InputAxis.height rowSize) (each InputAxis.height (offset.seq scalarSize))

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem row_size_ok (i : Fin m) :
    rowSize.Emits (natural i.val ++ system A b) (marks (EncodingSize.rationalVector (A i))) :=
  sum_ok (chain (skip _ _) (InputAxis.columns A b (.inl (Nat.zero_lt_of_lt i.isLt))))
    _ (fun j => chain (SystemOffsets.matrix A b i j) (scalar_ok _))

theorem system_size_ok : systemSize.Emits (system A b)
    (marks (rational_linear_system_encoding_size A b)) :=
  add_ok (sum_ok (InputAxis.rows A b) (fun i => EncodingSize.rationalVector (A i)) (row_size_ok A b))
    (sum_ok (InputAxis.rows A b) _ (fun i => chain (SystemOffsets.rhs A b i) (scalar_ok _)))

end FlatnessBits.Driver
