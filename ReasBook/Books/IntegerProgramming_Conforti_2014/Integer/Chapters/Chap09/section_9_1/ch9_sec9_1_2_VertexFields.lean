/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexFeasible

namespace FlatnessBits.VertexFields
open Binary BitRoutine RowArithmetic VertexTuples
open DescentPacket (wrap framed)
variable {n : ℕ} {s : Bits} {α : Type}

def write (f : Fin n → BitRoutine) :=
  gather (fun i => (f i).seq (wrap false)) (List.finRange n)

theorem written (f : Fin n → BitRoutine) (v : Fin n → Bits)
    (h : ∀ i, (f i).Emits s (v i)) : (write f).Emits s (blocks v) := by
  rw [blocks,List.ofFn_eq_map,List.flatMap_map]
  exact gathered _ _ _ (fun i => chain (h i) (framed _))

def point (v : Fin n → ℚ) := blocks (rational ∘ v)

theorem emitted (f : Fin n → BitRoutine) (v : Fin n → ℚ)
    (h : ∀ i, (f i).Emits s (rational (v i))) :
    (write f).Emits s (point v) := written _ _ h

theorem entry (v : Fin n → ℚ) (i : Fin n) :
    (RowCombine.atField i).Emits (point v) (rational (v i)) := lookup _ _

def plain (f : Fin n → BitRoutine) := gather f (List.finRange n)

theorem packed (f : Fin n → BitRoutine) (v : Fin n → ℚ)
    (h : ∀ i, (f i).Emits s (rational (v i))) :
    (plain f).Emits s (rationals v) := by
  rw [rationals,List.ofFn_eq_map,List.flatMap_map]
  exact gathered _ _ _ h

def entries (M : Matrix (Fin n) (Fin n) ℚ) := blocks (fun i => point (M i))
def matrix (D : VertexDeterminant.Table n) := write (fun i => write (D i))

theorem elements (D : VertexDeterminant.Table n) (M : Matrix (Fin n) (Fin n) ℚ)
    (h : VertexDeterminant.Reads D s M) : (matrix D).Emits s (entries M) :=
  written _ _ (fun i => emitted _ _ (h i))

end FlatnessBits.VertexFields
