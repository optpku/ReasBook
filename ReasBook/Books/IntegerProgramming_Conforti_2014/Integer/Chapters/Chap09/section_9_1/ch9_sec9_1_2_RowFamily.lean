/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowNumbers

namespace FlatnessBits.RowFamily
open Binary BitRoutine FieldOps GraphJoin
open RowNumbers (marks pairs)
open DescentPacket (wrap framed)
open RowAccess (indexed)
variable {m n : ℕ}

def count (n : ℕ) :=
  (ColumnSigns.extract n ColumnSelection.dropAll true).seq RecordCount.routine

theorem counted (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (count n).Emits (system A b) (marks m) := by
  have h := RecordCount.emits ((List.ofFn b).map FramePair.record)
  rw [List.flatMap_map,List.length_map,List.length_ofFn] at h
  exact chain (ColumnSigns.rhs_spec A b) h

def listing (n : ℕ) :=
  (together (wrap false) ((count n).seq RowNumbers.machine)).seq JobProgram.machine

def record (p : Bits) (j : Fin m) := frame p ++ marks j.val

theorem listed (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (listing n).Emits (system A b)
      ((List.finRange m).flatMap (frame ∘ record (system A b))) := by
  have h := chain (concat (framed (system A b))
    (chain (counted A b) (RowNumbers.emits m))) (JobProgram.writes _ _)
  simpa only [DescentWriter.put,RowNumbers.pairs,List.ofFn_eq_map,List.flatMap_map,
    Function.comp_def,zero_add,RowNumbers.pair,List.append_nil,record] using h

def address := together (drop.seq (wrap false)) peek

theorem addressed (p : Bits) (i : Fin m) :
    address.Emits (record p i) (indexed i.val p) :=
  concat (chain (dropped _ _) (framed _)) (peeked _ _)

/-- Run a fixed bit program on every row address of the supplied system.
The number of rows is read from the right hand side. -/
def visit (n : ℕ) (f : BitRoutine) :=
  (listing n).seq (RecordBroadcast.each (address.seq f))

theorem visited (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {f : BitRoutine} (g : Fin m → Bits)
    (h : ∀ i, f.Emits (indexed i.val (system A b)) (g i)) :
    (visit n f).Emits (system A b) ((List.finRange m).flatMap g) :=
  chain (listed A b) (RecordBroadcast.traverse (record (system A b)) g
    (List.finRange m) (fun i => chain (addressed _ _) (h i)))

theorem flags (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {f : BitRoutine} (g : Fin m → Bool)
    (h : ∀ i, f.Emits (indexed i.val (system A b)) [g i]) :
    (visit n f).Emits (system A b) (List.ofFn g) := by
  rw [List.ofFn_eq_map]
  have e : ∀ xs : List (Fin m), xs.flatMap (fun i => [g i]) = xs.map g := by
    intro xs
    induction xs <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,
      List.singleton_append,List.map_cons]
  rw [← e]
  exact visited A b _ h

end FlatnessBits.RowFamily
