/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OrthogonalTableCode
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpColumn
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalSweep

namespace FlatnessBits.PrintedCoefficient
open Binary BitRoutine Conforti96 RationalOrthogonal OrthogonalRatioCode OrthogonalTableCode
attribute [local irreducible] ratioCode build SharpColumn.transformed
variable {n : ℕ} {s : Bits}
variable (D : VertexDeterminant.Table n) (u : CutMatrix.Code n)

def source : Rows n := fun j i => SharpColumn.transformed D u i j
def rows := build (source D u) n
def read (j k : Fin n) := ratioCode (source D u j) (rows D u k)

variable (B : RationalBasis n) (U : Change n)
  (hd : VertexDeterminant.Reads D s B.basisMatrix) (hu : CutMatrix.Produces u s U)
include hd hu

theorem columns_ok : Reads (source D u) s (columns B U) :=
  fun j i => SharpColumn.changed D u _ U hd hu i j

theorem rows_ok : Reads (rows D u) s (orth B U) :=
  built (columns_ok D u B U hd hu) n

theorem emitted (j k : Fin n) : (read D u j k).Emits s (rational (coeff B U j k)) :=
  evaluated (columns_ok D u B U hd hu j) (rows_ok D u B U hd hu k)

end FlatnessBits.PrintedCoefficient
