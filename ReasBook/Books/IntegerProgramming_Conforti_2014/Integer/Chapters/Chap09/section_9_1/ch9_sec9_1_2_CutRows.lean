/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutAffine

namespace FlatnessBits.CutRows
open Binary BitRoutine GraphJoin FieldOps CutAffine LevelDispatch
open DescentPacket (wrap framed)
open RowFamily (count counted record)
open RowAccess (indexed)
variable {m n : ℕ}

def listing (n : ℕ) :=
  (together (wrap false) (sys.seq ((count (n + 1)).seq RowNumbers.machine))).seq
    JobProgram.machine

def address := together (drop.seq (wrap false)) (peek.seq sys)

def visit (n : ℕ) (f : BitRoutine) :=
  (listing n).seq (RecordBroadcast.each f)

def coefficient (k : Fin (n + 1)) := address.seq (RowAccess.cell k)
def rhs (n : ℕ) := address.seq (IntegerRows.rhs (n + 1))
def column (k : Fin n) (l : Fin (n + 1)) :=
  peek.seq (dir.seq (CutTransform.codes (n + 1) l k.succ))
def origin (l : Fin (n + 1)) := peek.seq (translation l)

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
  (d : Fin (n + 1) → ℤ) (j : ℤ)

theorem listed : (listing n).Emits (entry A b d j)
    ((List.finRange m).flatMap (frame ∘ record (entry A b d j))) := by
  have h := chain (concat (framed (entry A b d j))
    (chain (source A b d j) (chain (counted A b) (RowNumbers.emits m))))
    (JobProgram.writes _ _)
  simpa only [DescentWriter.put,RowNumbers.pairs,List.ofFn_eq_map,List.flatMap_map,
    Function.comp_def,zero_add,RowNumbers.pair,List.append_nil,record] using h

theorem visited {f : BitRoutine} (g : Fin m → Bits)
    (h : ∀ i, f.Emits (record (entry A b d j) i) (g i)) :
    (visit n f).Emits (entry A b d j) ((List.finRange m).flatMap g) :=
  chain (listed A b d j)
    (RecordBroadcast.traverse (record (entry A b d j)) g (List.finRange m) h)

variable (i : Fin m)
theorem addressed :
    address.Emits (record (entry A b d j) i) (indexed i.val (system A b)) :=
  concat (chain (dropped _ _) (framed _)) (chain (peeked _ _) (source A b d j))

theorem left (k : Fin (n + 1)) :
    (coefficient k).Emits (record (entry A b d j) i) (rational (A i k)) :=
  chain (addressed A b d j i) (RowAccess.cell_spec A b i k)

theorem right : (rhs n).Emits (record (entry A b d j) i) (rational (b i)) :=
  chain (addressed A b d j i) (IntegerRows.right A b i)

theorem linear (k : Fin n) (l : Fin (n + 1)) :
    (column k l).Emits (record (entry A b d j) i) (integer ((BranchSearch.makeCut d 0 0).D l k)) :=
  chain (peeked _ _) (chain (direction A b d j) (CutTransform.emits d l k.succ))

theorem shift (l : Fin (n + 1)) :
    (origin l).Emits (record (entry A b d j) i)
      (integer ((BranchSearch.makeCut d 0 0).origin j l)) :=
  chain (peeked _ _) (translated A b d j l)

end FlatnessBits.CutRows
