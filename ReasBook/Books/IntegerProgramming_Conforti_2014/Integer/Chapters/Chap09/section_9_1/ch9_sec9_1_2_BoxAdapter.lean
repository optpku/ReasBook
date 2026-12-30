/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoxWriting
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedValues
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueFields

/-! A fully compiled alternative at the boundary of the box step.
Start with the framed original system and one encoded radius. Extract
the two blocks directly from this tape. The dimension fixes the program,
but the number of rows, entry widths and radius are read at run time. -/
namespace FlatnessBits.BoxAdapter
open Polynomial Binary FramePair BoxWriting ColumnMachine
open BitRoutine (chain first second dup)

def keep (_ : ℕ) := true

private theorem all (qs : List ℚ) (i : ℕ) : select keep i qs = qs := by
  induction qs generalizing i with
  | nil => rfl
  | cons q qs ih => rw [select, ih]; rfl

def values (n : ℕ) (rhs : Bool) :=
  ColumnPass.attach n (if rhs then ColumnSelection.dropAll else keep) rhs
    (RecordBroadcast.each RoutedValues.field)

private theorem rewriteFields (qs : List ℚ) :
    (RecordBroadcast.each RoutedValues.field).Emits (pack record qs) (qs.flatMap rational) := by
  apply RecordBroadcast.traverse record rational
  intro q
  have he : fieldSolver.code = fieldCode := by
    dsimp only [fieldSolver, pair, ProgramChain.compose, FrameTail.lift, FrameMachine.headSolver,
      unsigned, SignedOutput.solver, fieldCode]
  exact BitRoutine.from_solver he FramePair.field_eval (FramePair.field_spec q)

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem matrix :
    (values n false).Emits (system A b) (data A) := by
  let s : SystemReader.Input := ⟨m, n, A, b⟩
  have ho : ColumnProgram.output keep false s =
      pack record ((List.ofFn (fun i ↦ A i)).flatMap List.ofFn) := by
    simp only [ColumnProgram.output, ColumnMachine.output, chosen, ColumnInput.rowsOf,
      Bool.false_eq_true, if_false, List.append_nil, all, pack, List.flatMap_assoc, s]
  apply ColumnPass.attach_spec s keep false
  rw [ho]
  have h := rewriteFields ((List.ofFn (fun i ↦ A i)).flatMap List.ofFn)
  rw [List.flatMap_assoc] at h
  exact h

theorem right :
    (values n true).Emits (system A b) (rationals b) := by
  apply ColumnPass.attach_spec ⟨m, n, A, b⟩ ColumnSelection.dropAll true
  rw [ColumnSelection.right]
  exact rewriteFields _

def done : BitRoutine := ⟨[.halt], fun _ ↦ 1, ⟨1, fun _ ↦ eval_one⟩⟩

def tag : BitRoutine :=
  ⟨QueueFields.frameCode, fun l ↦ 3 * l + 3, ⟨3 * X + 3, fun l ↦ by
    simp only [eval_add, eval_mul, eval_X, eval_ofNat]⟩⟩

theorem header :
    done.tail.tail.Emits (system A b) (natural m ++ natural n) := by
  have h : done.Emits (data A ++ rationals b) [] := ⟨1, rfl⟩
  have hx := second m.bits (second n.bits h)
  simp only [system, natural_frame, List.append_assoc, data, List.append_nil] at hx ⊢
  exact hx

def parts (n : ℕ) :=
  BitRoutine.duplicate.seq ((BitRoutine.head true (values n false)).seq
    (((values n true).seq tag).tail))

theorem parts_spec :
    (parts n).Emits (system A b) (frame (data A) ++ frame (rationals b)) := by
  have h : tag.Emits (rationals b) (frame (rationals b)) :=
    ⟨_, QueueFields.frame_run _ []⟩
  exact chain (dup _) (chain (first true _ (matrix A b)) (second _ (chain (right A b) h)))

def prepare (n : ℕ) :=
  BitRoutine.duplicate.seq ((parts n).tail.seq (BitRoutine.head false done.tail.tail))

theorem prepared :
    (prepare n).Emits (system A b)
      (natural m ++ natural n ++ (frame (data A) ++ frame (rationals b))) :=
  chain (dup _) (chain (second _ (parts_spec A b)) (first false _ (header A b)))

def writer (n : ℕ) : BitRoutine :=
  ⟨BoxStream.code (n + n) (BoxWriting.rows n), BoxStream.limit (n + n) (BoxWriting.rows n),
    ⟨C (12 + 5 * (n + n)) * X + C (20 * (n + n)) + C (BoxWriting.rows n).length + 5, fun l ↦ by
      simp only [BoxStream.limit, eval_add, eval_mul, eval_C, eval_X, eval_ofNat]⟩⟩

def routine (n : ℕ) := (BitRoutine.head false (prepare n)).seq (writer n)

open BranchSearch.BoxReduction in
theorem emits (r : ℤ) :
    (routine n).Emits (frame (system A b) ++ rational (r : ℚ))
      (system (BranchSearch.BoxReduction.matrix A) (rhs b n r)) := by
  obtain ⟨t, ht, _⟩ := BoxWriting.linear A b r
  have hc : (writer n).Emits (BoxWriting.input A b r)
      (system (BranchSearch.BoxReduction.matrix A) (rhs b n r)) := ⟨t, ht⟩
  have hp := first false (rational (r : ℚ)) (prepared A b)
  simp only [FrameMachine.output, Bool.false_eq_true, if_false, List.append_assoc] at hp
  exact chain hp hc

end FlatnessBits.BoxAdapter
