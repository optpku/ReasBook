/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RecordExpand
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedInput

/-! Turn the selected streams into the rational fields for the elimination.
The last-column sign of the first operand tells a pair from a singleton.
No row list or externally supplied row count is needed at runtime. -/
namespace FlatnessBits.RoutedValues
open Binary FramePair ProjectionRoute ProjectionPairs
open BitRoutine (dup first second chain rev)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def side (l : Bool) : Projection.Index m → Fin m :=
  if l then ProjectionSources.left else ProjectionSources.right

def stream (l : Bool) (j : Option (Fin (n + 1))) (p : BitRoutine) :=
  let src := readColumn (if l then RecordExpand.broadcast else RecordBroadcast.broadcast) j
  BitRoutine.duplicate.seq (src.tail.seq ((BitRoutine.head true (ProjectionFlags.program n)).seq
    ((BitRoutine.head true BitRoutine.reverse).seq (MaskFilter.routine.seq p))))

def values (l : Bool) (j : Option (Fin (n + 1))) :=
  (Projection.rows A).map (value A b j ∘ side l)

theorem stream_spec (l : Bool) (j : Option (Fin (n + 1))) {p : BitRoutine} {y : Bits}
    (hp : p.Emits (ColumnMachine.pack FramePair.record (values A b l j)) y) :
    (stream l j p).Emits (system A b) y := by
  let f := FramePair.record ∘ value A b j ∘ (side l : Projection.Index m → Fin m)
  have h : (readColumn (if l then RecordExpand.broadcast else RecordBroadcast.broadcast) j).Emits
      (system A b) (((candidates m).map f).flatMap frame) := by
    apply read_spec A b j
    cases l
    · exact RecordBroadcast.right_table (FramePair.record ∘ value A b j)
    · exact RecordExpand.left_table (FramePair.record ∘ value A b j)
  have hs := MaskFilter.emits (bits A) ((candidates m).map f)
    (by rw [bits_length,List.length_map,candidates_length])
  rw [ProjectionSources.selected,show ((Projection.rows A).map f).flatMap frame =
    (Projection.rows A).flatMap (fun i ↦ frame (f i)) from List.flatMap_map _ _ _] at hs
  rw [ColumnMachine.pack,values,List.flatMap_map] at hp
  exact chain (dup _) (chain (second _ h) (chain (first true _ (ProjectionFlags.produces A b))
    (chain (first true _ (rev _)) (chain hs hp))))

def field : BitRoutine :=
  ⟨FramePair.fieldCode,FramePair.fieldFuel,⟨FramePair.fieldSolver.bound,FramePair.field_eval⟩⟩

def program (l : Bool) (j : Option (Fin (n + 1))) :=
  stream l j (RecordBroadcast.each field)

theorem encode (l : Bool) (j : Option (Fin (n + 1))) :
    (program l j).Emits (system A b) ((values A b l j).flatMap rational) := by
  apply stream_spec
  apply RecordBroadcast.traverse FramePair.record rational
  intro q
  have he : fieldSolver.code = fieldCode := by
    dsimp only [fieldSolver,pair,ProgramChain.compose,FrameTail.lift,FrameMachine.headSolver,
      unsigned,SignedOutput.solver,fieldCode]
  exact BitRoutine.from_solver he FramePair.field_eval (FramePair.field_spec q)

def tags (n : ℕ) :=
  stream true (some (Fin.last n)) (ColumnSigns.classify.seq (ProjectionFlags.takeBit 0))

theorem tag_spec :
    (tags n).Emits (system A b) ((Projection.rows A).map Sum.isLeft) := by
  let xs := values A b true (some (Fin.last n))
  have he : xs.map (MaskBit.get 0) = (Projection.rows A).map Sum.isLeft := by
    dsimp only [xs,values]
    rw [List.map_map]
    refine List.map_congr_left fun r hr ↦ ?_
    change decide (0 < A (ProjectionSources.left r) (Fin.last n)) = r.isLeft
    rcases r with ⟨i,k⟩ | i
    · exact decide_eq_true ((Projection.pair_mem A i k).mp hr).1
    · change decide (0 < A i (Fin.last n)) = false
      rw [(Projection.single_mem A i).mp hr]
      simp
  rw [← he]
  exact stream_spec A b _ _ (chain (ColumnSigns.classify_spec xs) (ProjectionFlags.one 0 xs))

end FlatnessBits.RoutedValues
