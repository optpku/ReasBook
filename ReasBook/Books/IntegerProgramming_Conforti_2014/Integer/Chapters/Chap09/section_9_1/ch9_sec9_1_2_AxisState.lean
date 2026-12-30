/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OuterRounding

/-! Uniform reads of the three fields of the existing execution state.
The addressed and whole-table interfaces use the same input layout. -/
namespace FlatnessBits.AxisState
open Binary BitRoutine Columns FieldOps
open SharpState (state entries)
open RowAccess (indexed)
open FieldOffset (query cell carry offset)
open VertexTuples (blocks)
attribute [local irreducible] FieldOffset.cell FieldOffset.offset AxisMatrix.matrixBits
  AxisMatrix.rhsBits
variable {n : ℕ} (U : ZMatrix n) (M : Shape n) (a : Fin n → ℚ)

def load := peek.tail.tail.seq (RecordAt.routine.tail.seq RecordAt.routine)
def shape := drop.tail.tail.seq cell
def center := drop.tail.seq offset

theorem loaded (i j : Fin n) :
    load.Emits (indexed j.val (indexed i.val (state U M a))) (integer (U i j)) :=
  chain (second _ (second _ (peeked _ _)))
    (chain (second _ (RowAccess.select i (fun k => blocks (integer ∘ U k))))
      (RowAccess.select j (integer ∘ U i)))

theorem shaped (i j : Fin n) :
    shape.Emits (query j.val i.val (state U M a)) (rational (M i j)) :=
  chain (carry j.val (carry i.val (dropped _ _))) (SystemOffsets.matrix M a i j)

theorem centered (i : Fin n) :
    center.Emits (natural i.val ++ state U M a) (rational (a i)) :=
  chain (carry i.val (dropped _ _)) (SystemOffsets.rhs M a i)

def pack := duplicate.seq (AxisMatrix.rhsBits.tail.seq (head true AxisMatrix.matrixBits))
def fields := frame (VertexFields.entries M) ++ VertexFields.point a
def all := pack.tail
def table := frame (entries U) ++ fields M a

theorem packed : pack.Emits (system M a) (fields M a) :=
  chain (dup _) (chain (second _ (AxisMatrix.rhs_ok M a)) (first true _ (AxisMatrix.square M a)))

theorem read : all.Emits (state U M a) (table U M a) :=
  second _ (packed M a)

end FlatnessBits.AxisState
