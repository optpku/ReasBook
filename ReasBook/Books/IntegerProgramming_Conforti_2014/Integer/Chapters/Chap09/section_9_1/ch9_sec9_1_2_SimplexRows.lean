/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SimplexPick
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UniformGrid

namespace FlatnessBits.SimplexRows
open Binary BitRoutine FieldOps FrameDet GraphJoin
open VertexConstraint (fetch fetched)
open RowFamily (record)
open SimplexScore (data)
open scoped Matrix
attribute [local irreducible] GaugeProduct.product GaugeProduct.difference GaugeProduct.sum
variable {m n : ℕ}

def packet (u : Point n) (z : Frame n) (w : Bits) := frame (data u z) ++ w
def original (i : Fin n) := (fetch drop).seq (RowAccess.cell i)
def matrix (i j : Fin n) := peek.seq (peek.seq (SimplexScore.table n i j))
def origin (i : Fin n) := peek.seq (peek.seq (SimplexScore.base i))

def dot (f g : Fin n → BitRoutine) :=
  GaugeProduct.sum (fun k => GaugeProduct.product (f k) (g k))

theorem evaluated {s : Bits} (f g : Fin n → BitRoutine) (x y : Point n)
    (hx : ∀ i, (f i).Emits s (rational (x i))) (hy : ∀ i, (g i).Emits s (rational (y i))) :
    (dot f g).Emits s (rational (x ⬝ᵥ y)) :=
  GaugeProduct.summed _ (fun k => x k * y k) (fun k => GaugeProduct.times (hx k) (hy k))

def entry (j : Fin n) := dot original (fun k => matrix k j)
def row (n : ℕ) := VertexFields.plain (entry (n := n))
def rhs (n : ℕ) := GaugeProduct.difference ((fetch drop).seq (IntegerRows.rhs n))
  (dot (original (n := n)) origin)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (u : Point n) (z : Frame n) (i : Fin m)

theorem read (k : Fin n) :
    (original k).Emits (record (packet u z (system A b)) i) (rational (A i k)) :=
  chain (fetched A b (dropped _ _) i) (RowAccess.cell_spec A b i k)

theorem rows : (row n).Emits (record (packet u z (system A b)) i)
    (rationals ((A * FrameDet.matrix u z) i)) := by
  apply VertexFields.packed
  intro j
  exact evaluated _ _ (A i) (fun k => FrameDet.matrix u z k j) (read A b u z i)
    (fun k => chain (peeked _ _) (chain (peeked _ _) (SimplexScore.reads u z k j)))

theorem translated : (rhs n).Emits (record (packet u z (system A b)) i)
    (rational ((b - A *ᵥ u) i)) :=
  GaugeProduct.minus (chain (fetched A b (dropped _ _) i) (IntegerRows.right A b i))
    (evaluated _ _ (A i) u (read A b u z i)
      (fun k => chain (peeked _ _) (chain (peeked _ _) (SimplexScore.anchor u z k))))

end FlatnessBits.SimplexRows
