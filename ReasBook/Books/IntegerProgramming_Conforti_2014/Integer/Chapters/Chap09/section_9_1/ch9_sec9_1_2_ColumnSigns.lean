/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnSelection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectionMasks

/-! Compute signs on just the requested column, or on the right-hand
side. The input is the original variable-length encoding. -/
namespace FlatnessBits.ColumnSigns
open Polynomial ColumnSelection
open BitRoutine (Emits chain from_solver)

def extract (d : ℕ) (f : ℕ → Bool) (rhs : Bool) : BitRoutine :=
  ⟨ColumnProgram.code d f rhs,ColumnProgram.fuel,
    ⟨(ColumnProgram.solver d f rhs).bound,ColumnProgram.fuel_eq d f rhs⟩⟩

def classify : BitRoutine :=
  ⟨FrameMachine.code true false RecordSign.code,fun n ↦ n*(2*n+4*(2*n+5)+2)+2,
    ⟨(FrameMachine.listSolver false RecordSign.solver).bound,fun n ↦ by
      simp only [FrameMachine.listSolver,RecordSign.solver,eval_add,eval_mul,eval_ofNat,eval_X]⟩⟩

theorem classify_spec (xs : List ℚ) :
    classify.Emits (ColumnMachine.pack FramePair.record xs) (xs.flatMap RecordSign.result) := by
  have h : (FrameMachine.listSolver false RecordSign.solver).Produces
      (ColumnMachine.pack FramePair.record xs) (xs.flatMap RecordSign.result) :=
    FrameMachine.list_spec false FramePair.record RecordSign.result xs RecordSign.produces
  apply from_solver _ _ h
  · dsimp only [classify,FrameMachine.listSolver,RecordSign.solver]
  · intro n
    simp only [classify,FrameMachine.listSolver,RecordSign.solver,eval_add,eval_mul,eval_ofNat,eval_X]

variable {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)

theorem extract_spec (j : Fin d) :
    (extract d (atCol j.val) false).Emits (system A b)
      (ColumnMachine.pack FramePair.record (column A j)) :=
  from_solver (ColumnProgram.code_eq _ _ _) (ColumnProgram.fuel_eq _ _ _)
    (ColumnSelection.produces A b j)

theorem rhs_spec :
    (extract d dropAll true).Emits (system A b)
      (ColumnMachine.pack FramePair.record (List.ofFn b)) :=
  from_solver (ColumnProgram.code_eq _ _ _) (ColumnProgram.fuel_eq _ _ _)
    (ColumnSelection.rhs_produces A b)

def columnProgram (j : Fin d) := (extract d (atCol j.val) false).seq classify
def rightProgram (d : ℕ) := (extract d dropAll true).seq classify

theorem column_spec (j : Fin d) : (columnProgram j).Emits (system A b)
    ((column A j).flatMap RecordSign.result) :=
  chain (extract_spec A b j) (classify_spec _)

theorem right_spec : (rightProgram d).Emits (system A b)
    ((List.ofFn b).flatMap RecordSign.result) :=
  chain (rhs_spec A b) (classify_spec _)

variable {n : ℕ} (U : Matrix (Fin m) (Fin (n + 1)) ℚ)

theorem last_spec : (columnProgram (Fin.last n)).Emits (system U b) (ProjectionMasks.masks U) := by
  have h := column_spec U b (Fin.last n)
  simpa only [column,List.ofFn_eq_map,List.flatMap_map,Function.comp_def,ProjectionMasks.masks] using h

theorem readback :
    let p := columnProgram (Fin.last n)
    ∃ xs t, run p.code (system U b) (p.fuel (system U b).length) = some (xs,t) ∧
      ProjectionMasks.recover m xs = some (Projection.rows U) ∧
      xs.length = 3*m ∧ xs.length < t ∧ t ≤ p.fuel (system U b).length := by
  obtain ⟨t,ht,hl,hb⟩ := BitRoutine.measured (last_spec b U)
  exact ⟨_,t,ht,ProjectionMasks.execution U,ProjectionMasks.masks_length U,hl,hb⟩

end FlatnessBits.ColumnSigns
