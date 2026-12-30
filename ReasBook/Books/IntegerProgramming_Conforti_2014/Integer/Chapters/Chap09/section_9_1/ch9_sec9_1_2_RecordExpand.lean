/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RecordCopies
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectionRoute

/-! Form all first operands in row-major order, keeping singleton rows
at the end. Both original columns and right-hand sides use the same code. -/
namespace FlatnessBits.RecordExpand
open Binary ProjectionSources ProjectionPairs RecordBroadcast
open BitRoutine (chain dup first)

def expand := BitRoutine.duplicate.seq ((BitRoutine.head true RecordCount.routine).seq
  (RecordCopies.routine.seq (each repeatWord)))

private theorem repeated (k : ℕ) (x : Bits) :
    repeatWord.Emits (frame (frame x) ++ List.replicate k true)
      ((List.replicate (k+1) x).flatMap frame) := by
  rw [List.flatMap_replicate,List.replicate_succ',List.flatten_append,List.flatten_singleton]
  exact copies k (frame x)

theorem expanded (xs : List Bits) :
    expand.Emits (xs.flatMap frame)
      ((xs.flatMap fun x ↦ List.replicate xs.length x).flatMap frame) := by
  refine chain (dup _) (chain (first true _ (RecordCount.emits xs)) ?_)
  rw [List.flatMap_assoc]
  cases xs with
  | nil =>
    have h := traverse _ _ [] (repeated 0)
    exact chain RecordCopies.empty h
  | cons x xs =>
    exact chain (RecordCopies.emits xs.length (x::xs))
      (traverse _ _ (x::xs) (repeated xs.length))

def broadcast := BitRoutine.duplicate.seq (BitRoutine.head false expand)

theorem emits (xs : List Bits) :
    broadcast.Emits (xs.flatMap frame)
      ((xs.flatMap (fun x ↦ List.replicate xs.length x) ++ xs).flatMap frame) := by
  rw [List.flatMap_append]
  exact chain (dup _) (first false _ (expanded xs))

theorem left_table {m : ℕ} (f : Fin m → Bits) :
    broadcast.Emits (((List.finRange m).map f).flatMap frame)
      (((candidates m).map (f ∘ left)).flatMap frame) := by
  rw [← List.map_map,left_candidates,List.map_append,List.map_flatMap]
  simpa only [List.length_map,List.length_finRange,List.flatMap_map,List.map_replicate] using
    emits ((List.finRange m).map f)

end FlatnessBits.RecordExpand

namespace FlatnessBits.ProjectionRoute
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def leftProgram (j : Option (Fin (n + 1))) :=
  applyMask n (readColumn RecordExpand.broadcast j)

theorem left_spec (j : Option (Fin (n + 1))) :
    (leftProgram j).Emits (system A b) (output A b j ProjectionSources.left) :=
  routed A b _ (read_spec A b j (RecordExpand.left_table _))

end FlatnessBits.ProjectionRoute
