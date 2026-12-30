/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RecordBroadcast
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectionFlags
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MaskFilter

/-! Read any column or the right-hand side from the original system, materialize
the candidate records, then apply the mask computed from the last column. -/
namespace FlatnessBits.ProjectionRoute
open Binary ProjectionPairs ColumnSelection
open BitRoutine (chain dup first second rev)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def value : Option (Fin (n + 1)) → Fin m → ℚ
  | some j => fun i ↦ A i j
  | none => b

def readColumn (p : BitRoutine) : Option (Fin (n + 1)) → BitRoutine
  | some j => ColumnPass.attach (n + 1) (atCol j.val) false p
  | none => ColumnPass.attach (n + 1) dropAll true p

theorem read_spec (j : Option (Fin (n + 1))) {p : BitRoutine} {y : Bits}
    (h : p.Emits (((List.finRange m).map (FramePair.record ∘ value A b j)).flatMap frame) y) :
    (readColumn p j).Emits (system A b) y := by
  cases j with
  | none =>
    apply ColumnPass.attach_spec ⟨m,n + 1,A,b⟩
    rw [ColumnSelection.right,ColumnMachine.pack,List.ofFn_eq_map,List.flatMap_map]
    rw [List.flatMap_map] at h
    exact h
  | some j =>
    apply ColumnPass.attach_spec ⟨m,n + 1,A,b⟩
    rw [extract,column,ColumnMachine.pack,List.ofFn_eq_map,List.flatMap_map]
    rw [List.flatMap_map] at h
    exact h

def applyMask (n : ℕ) (src : BitRoutine) : BitRoutine :=
  BitRoutine.duplicate.seq (src.tail.seq ((BitRoutine.head true (ProjectionFlags.program n)).seq
    ((BitRoutine.head true BitRoutine.reverse).seq MaskFilter.routine)))

theorem routed {src : BitRoutine} (f : Projection.Index m → Bits)
    (h : src.Emits (system A b) (((candidates m).map f).flatMap frame)) :
    (applyMask n src).Emits (system A b) (((Projection.rows A).map f).flatMap frame) := by
  have hs := MaskFilter.emits (bits A) ((candidates m).map f)
    (by rw [bits_length,List.length_map,candidates_length])
  rw [ProjectionSources.selected] at hs
  exact chain (dup _) (chain (second _ h) (chain (first true _ (ProjectionFlags.produces A b))
    (chain (first true _ (rev _)) hs)))

def output (j : Option (Fin (n + 1))) (side : Projection.Index m → Fin m) : Bits :=
  ((Projection.rows A).map ((FramePair.record ∘ value A b j) ∘ side)).flatMap frame

def rightProgram (j : Option (Fin (n + 1))) :=
  applyMask n (readColumn RecordBroadcast.broadcast j)

theorem right_spec (j : Option (Fin (n + 1))) :
    (rightProgram j).Emits (system A b) (output A b j ProjectionSources.right) :=
  routed A b _ (read_spec A b j (RecordBroadcast.right_table _))

end FlatnessBits.ProjectionRoute
