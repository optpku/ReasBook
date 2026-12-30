/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisVisit

/-! Rows, columns and right hand sides in the existing framed format.
No array of indices or intermediate list is supplied by the caller. -/
namespace FlatnessBits.AxisMatrix
open Binary BitRoutine InputAxis FieldOffset SystemOffsets
open AxisVisit (table table_spec)
open VertexTuples (blocks)
open VertexFields (point)
attribute [local irreducible] FieldOffset.cell FieldOffset.offset InputAxis.breadth InputAxis.height
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def row := table (FieldOps.drop.seq breadth) cell
def matrixBits := table height row
def rhsBits := table height offset

theorem row_ok (i : Fin m) :
    row.Emits (natural i.val ++ system A b) (point (A i)) := by
  have hc := chain (FieldOps.dropped i.val.bits (system A b))
    (columns A b (.inl (Nat.zero_le _ |>.trans_lt i.isLt)))
  rw [← FramePair.natural_frame] at hc
  exact table_spec hc (rational ∘ A i) (fun j => matrix A b i j)

theorem matrix_ok : matrixBits.Emits (system A b) (blocks fun i => point (A i)) :=
  table_spec (rows A b) _ (row_ok A b)

theorem rhs_ok : rhsBits.Emits (system A b) (point b) :=
  table_spec (rows A b) (rational ∘ b) (rhs A b)

theorem square (M : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) :
    matrixBits.Emits (system M a) (VertexFields.entries M) := matrix_ok M a

end FlatnessBits.AxisMatrix
