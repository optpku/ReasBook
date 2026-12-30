/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnSigns

/-! Attach a continuation to the selected records. Right association
compiles each stage once, with no recompilation of an entire prefix. -/
namespace FlatnessBits.ColumnPass
open Polynomial ColumnSelection
open BitRoutine (chain from_solver)
variable {m n d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)

def readTable : BitRoutine :=
  ⟨TableInput.code,fun n ↦ 4*n+2,⟨4*X+2,fun n ↦ by
    simp only [eval_add,eval_mul,eval_ofNat,eval_X]⟩⟩

def counter : BitRoutine :=
  ⟨ColumnInput.code,fun n ↦ 62*n+24,⟨62*X+24,fun n ↦ by
    simp only [eval_add,eval_mul,eval_ofNat,eval_X]⟩⟩

def filterCols (d : ℕ) (f : ℕ → Bool) (rhs : Bool) : BitRoutine :=
  ⟨ColumnMachine.code d f rhs,fun n ↦ 3*n+2,⟨3*X+2,fun n ↦ by
    simp only [eval_add,eval_mul,eval_ofNat,eval_X]⟩⟩

def attach (d : ℕ) (f : ℕ → Bool) (rhs : Bool) (p : BitRoutine) :=
  readTable.seq (counter.seq ((filterCols d f rhs).seq p))

theorem attach_spec (s : SystemReader.Input) (f : ℕ → Bool) (rhs : Bool)
    {p : BitRoutine} {y : Bits} (h : p.Emits (ColumnProgram.output f rhs s) y) :
    (attach s.n f rhs p).Emits s.encode y := by
  have h₁ : readTable.Emits s.encode (TableOutput.input s) := by
    refine from_solver rfl ?_ (TableInput.produces s)
    intro k
    simp only [TableInput.solver,readTable,eval_add,eval_mul,eval_ofNat,eval_X]
  have h₂ : counter.Emits (TableOutput.input s) (ColumnMachine.input FramePair.record
      (ColumnInput.rowsOf s) (ColumnInput.rhsOf s)) := by
    refine from_solver rfl ?_ (ColumnInput.produces s)
    intro k
    simp only [ColumnInput.solver,counter,eval_add,eval_mul,eval_ofNat,eval_X]
  have h₃ : (filterCols s.n f rhs).Emits (ColumnMachine.input FramePair.record
      (ColumnInput.rowsOf s) (ColumnInput.rhsOf s)) (ColumnProgram.output f rhs s) := by
    refine from_solver rfl ?_ (ColumnMachine.produces f rhs FramePair.record
      (ColumnInput.rowsOf s) (ColumnInput.rhsOf s))
    intro k
    simp only [ColumnMachine.solver,filterCols,eval_add,eval_mul,eval_ofNat,eval_X]
  exact chain h₁ (chain h₂ (chain h₃ h))

def onSigns (d : ℕ) (f : ℕ → Bool) (rhs : Bool) (p : BitRoutine) :=
  attach d f rhs (ColumnSigns.classify.seq p)

theorem onCol (j : Fin d) {p : BitRoutine} {y : Bits}
    (h : p.Emits ((column A j).flatMap RecordSign.result) y) :
    (onSigns d (atCol j.val) false p).Emits (system A b) y := by
  apply attach_spec ⟨m,d,A,b⟩
  rw [extract]
  exact chain (ColumnSigns.classify_spec _) h

theorem onRight {p : BitRoutine} {y : Bits}
    (h : p.Emits ((List.ofFn b).flatMap RecordSign.result) y) :
    (onSigns d dropAll true p).Emits (system A b) y := by
  apply attach_spec ⟨m,d,A,b⟩
  rw [right]
  exact chain (ColumnSigns.classify_spec _) h

variable (U : Matrix (Fin m) (Fin (n + 1)) ℚ)

theorem onLast {p : BitRoutine} {y : Bits}
    (h : p.Emits (ProjectionMasks.masks U) y) :
    (onSigns (n+1) (atCol n) false p).Emits (system U b) y := by
  apply onCol U b (Fin.last n)
  simpa only [column,List.ofFn_eq_map,List.flatMap_map,Function.comp_def,ProjectionMasks.masks] using h

end FlatnessBits.ColumnPass
