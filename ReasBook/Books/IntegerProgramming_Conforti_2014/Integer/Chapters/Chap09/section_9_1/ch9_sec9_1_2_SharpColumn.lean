/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpChoice

namespace FlatnessBits.SharpColumn
open Binary BitRoutine Columns VertexDeterminant
open SharpChoice (Pair Reads)
attribute [local irreducible] CutDot.routine SimplexRows.dot
variable {n : ℕ} {s : Bits} (D : Table n) (u v : CutMatrix.Code n)

def transformed : Table n :=
  Matrix.of fun i j => CutDot.routine (D i) (fun k => v k j)

def squareCode (j : Fin n) :=
  let f := fun i => transformed D v i j
  SimplexRows.dot f f

def record (j : Fin n) : Pair := (squareCode D v j, CutAffine.vec (u j))

variable (C : Shape n) (U V : ZMatrix n)

theorem changed (hd : VertexDeterminant.Reads D s C) (hv : CutMatrix.Produces v s V) :
    VertexDeterminant.Reads (transformed D v) s (change C V) := by
  intro i j
  exact CutDot.computes _ _ (C i) (V.col j) (hd i) (fun k => hv k j)

theorem squared (hd : VertexDeterminant.Reads D s C) (hv : CutMatrix.Produces v s V) (j : Fin n) :
    (squareCode D v j).Emits s (rational (square (change C V) j)) :=
  let h := fun i => changed D v C V hd hv i j
  SimplexRows.evaluated _ _ ((change C V).col j) ((change C V).col j) h h

theorem recorded (hd : VertexDeterminant.Reads D s C) (hu : CutMatrix.Produces u s U)
    (hv : CutMatrix.Produces v s V) (i : Fin n) :
    SharpChoice.Reads (square (change C V)) (fun j => vector (U j)) s (record D u v i) i :=
  ⟨squared D v C V hd hv i, CutAffine.collected _ _ (hu i)⟩

end FlatnessBits.SharpColumn
