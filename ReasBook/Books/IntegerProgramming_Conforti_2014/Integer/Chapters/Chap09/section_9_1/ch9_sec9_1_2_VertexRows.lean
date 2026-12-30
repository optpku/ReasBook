/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexTuples

namespace FlatnessBits.VertexRows
open Binary BitRoutine FieldOps GraphJoin RowProduct VertexTuples
open RowFamily (count counted record)
open DescentPacket (framed wrap)
open RecordBroadcast (each traverse)
variable {m n : ℕ} {p : BitRoutine} {s : Bits}

def markers (i : Fin m) := RowNumbers.marks i.val

def broadcast (n : ℕ) (p : BitRoutine) :=
  (together (wrap false) (p.seq ((count n).seq RowNumbers.machine))).seq JobProgram.machine

def numbers (n : ℕ) := (RowFamily.listing n).seq (each (drop.seq (wrap false)))

def input (w : Bits) (r : Fin n → Fin m) := frame w ++ blocks (markers ∘ r)

def listing (n : ℕ) :=
  (together (wrap false) ((numbers n).seq ((routine n).seq mark))).seq JobProgram.machine

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem records (h : p.Emits s (system A b)) :
    (broadcast n p).Emits s (items (record s) (List.finRange m)) := by
  have he := chain (concat (framed s)
    (chain h (chain (counted A b) (RowNumbers.emits m)))) (JobProgram.writes _ _)
  simpa only [DescentWriter.put,RowNumbers.pairs,List.ofFn_eq_map,List.flatMap_map,
    Function.comp_def,zero_add,RowNumbers.pair,List.append_nil,record,items] using he

theorem indices : (numbers n).Emits (system A b) (items markers (List.finRange m)) := by
  refine chain (RowFamily.listed A b) (traverse (record (system A b))
    (frame ∘ markers) (List.finRange m) ?_)
  intro i
  exact chain (dropped _ _) (framed _)

theorem listed : (listing n).Emits (system A b)
    (items (input (system A b)) (VertexTest.tuples m n)) :=
  chain (concat (framed _) (chain (indices A b)
    (chain (VertexTuples.all markers n) (packed _ _)))) (copies _ _ _)

def address (i : Fin n) := together (drop.seq ((RowCombine.atField i).seq (wrap false))) peek

theorem addressed (r : Fin n → Fin m) (i : Fin n) :
    (address i).Emits (input (system A b) r) (RowAccess.indexed (r i).val (system A b)) :=
  concat (chain (dropped _ _) (chain (lookup (markers ∘ r) i) (framed _))) (peeked _ _)

end FlatnessBits.VertexRows
