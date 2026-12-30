/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexFields

namespace FlatnessBits.VertexSelect
open Binary BitRoutine GraphJoin VertexRows VertexDeterminant RowFilter
open MatrixCommit (copy_spec)
open FieldBranch (selected)
open DescentPacket (wrap framed)
open FieldOps (peek peeked)
attribute [local irreducible] VertexDeterminant.code coordinate VertexFeasible.test VertexFields.write
variable {m n : ℕ} {s y : Bits} {a f : BitRoutine} {u : Bool}

theorem retain (ha : a.Emits s [u]) (hf : u = true → f.Emits s y) :
    (keep a f).Emits s (if u then y else []) := by
  refine chain (concat ha (copy_spec _)) ?_
  cases u
  · exact selected _ _ false (show erase.Emits s [] from ⟨1,rfl⟩)
  · exact selected _ _ true (hf rfl)

def rows (n : ℕ) : Table n := Matrix.of fun i j => (address i).seq (RowAccess.cell j)
def rhs (i : Fin n) := (address i).seq (IntegerRows.rhs n)
def nonsingular (n : ℕ) := (code (rows n)).seq VertexQuotient.nonzero
def coord (j : Fin n) := coordinate (rows n) rhs j
def save (n : ℕ) := (VertexFields.write (coord (n := n))).seq (wrap false)
def routine (n : ℕ) := keep (nonsingular n) (keep (VertexFeasible.test (n := n) peek coord) (save n))

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (r : Fin n → Fin m)

theorem reads : Reads (rows n) (input (system A b) r) (A.submatrix r id) :=
  fun i j => chain (addressed A b r i) (RowAccess.cell_spec A b (r i) j)

theorem tested : (nonsingular n).Emits (input (system A b) r)
    [decide ((A.submatrix r id).det ≠ 0)] :=
  chain (determinant _ _ (reads A b r)) (VertexQuotient.checked _)

theorem coordinates (hu : IsUnit (A.submatrix r id).det) (k : Fin n) :
    (coord k).Emits (input (system A b) r) (rational (VertexTest.candidate A b r k)) :=
  solved _ _ (reads A b r) rhs (b ∘ r)
    (fun i => chain (addressed A b r i) (IntegerRows.right A b (r i))) hu k

theorem selected_entry : (routine n).Emits (input (system A b) r)
    (if VertexList.valid A b r then frame (VertexFields.point (VertexTest.candidate A b r))
      else []) := by
  simp only [VertexList.valid,Bool.and_eq_true,ite_and]
  refine retain (tested A b r) ?_
  intro ht
  have hc := coordinates A b r (isUnit_iff_ne_zero.mpr (of_decide_eq_true ht))
  refine retain (VertexFeasible.checked A b _ _ (peeked _ _) hc) ?_
  intro _
  exact chain (VertexFields.emitted _ _ hc) (framed _)

end FlatnessBits.VertexSelect
