/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScoreFold

namespace FlatnessBits.SimplexScore
open Binary BitRoutine FieldOps FrameDet
open VertexFields (point entry)
open VertexTuples (blocks lookup)
open RowCombine (atField)
attribute [local irreducible] GaugeProduct.difference GaugeProduct.product VertexDeterminant.code
variable {n : ℕ}

def data (u : Point n) (z : Frame n) := frame (point u) ++ blocks (point ∘ z)
def base (i : Fin n) := peek.seq (atField i)
def location (i j : Fin n) := drop.seq ((atField j).seq (atField i))
def table (n : ℕ) : VertexDeterminant.Table n :=
  Matrix.of fun i j => GaugeProduct.difference (location i j) (base i)
def det (n : ℕ) := VertexDeterminant.code (table n)
def routine (n : ℕ) := GaugeProduct.product (det n) (det n)
def score (u : Point n) (z : Frame n) := (matrix u z).det ^ 2

variable (u : Point n) (z : Frame n)

theorem anchor (i : Fin n) : (base i).Emits (data u z) (rational (u i)) :=
  chain (peeked _ _) (entry _ _)

theorem vertex (i j : Fin n) : (location i j).Emits (data u z) (rational (z j i)) :=
  chain (dropped _ _) (chain (lookup (point ∘ z) j) (entry _ _))

theorem reads : VertexDeterminant.Reads (table n) (data u z) (matrix u z) :=
  fun i j => GaugeProduct.minus (vertex u z i j) (anchor u z i)

theorem emitted : (routine n).Emits (data u z) (rational (score u z)) := by
  have h := VertexDeterminant.determinant _ _ (reads u z)
  rw [score,sq]
  exact GaugeProduct.times h h

end FlatnessBits.SimplexScore
