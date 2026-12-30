/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitSystem
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RecordAt
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedDomain
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowNonzero

/-! Access a rational coefficient by a unary row address and a column
chosen at compilation. The row address ranges over the actual input size. -/
namespace FlatnessBits.RowAccess
open Binary Polynomial FramePair
open BitRoutine (chain second)

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m)

def indexed (k : ℕ) (xs : Bits) := frame (List.replicate k true) ++ xs

theorem select (v : Fin m → Bits) :
    RecordAt.routine.Emits (indexed i.val ((List.ofFn v).flatMap frame)) (v i) := by
  have h : i.val < (List.ofFn v).length := by simpa using i.isLt
  have e := List.take_append_drop i.val (List.ofFn v)
  rw [List.drop_eq_getElem_cons h,List.getElem_ofFn] at e
  have hs := RecordAt.emits ((List.ofFn v).take i.val) ((List.ofFn v).drop (i.val+1)) (v i)
  rw [List.length_take,min_eq_left h.le,e] at hs
  exact hs

def cell (j : Fin n) : BitRoutine :=
  (ColumnSigns.extract n (ColumnSelection.atCol j.val) false).tail.seq
    (RecordAt.routine.seq RoutedValues.field)

theorem cell_spec (j : Fin n) :
    (cell j).Emits (indexed i.val (system A b)) (rational (A i j)) := by
  have hx := ColumnSigns.extract_spec A b j
  have hs := select i (record ∘ fun k ↦ A k j)
  rw [← List.map_ofFn,List.flatMap_map] at hs
  have he : fieldSolver.code = fieldCode := by
    dsimp only [fieldSolver,pair,ProgramChain.compose,FrameTail.lift,FrameMachine.headSolver,
      unsigned,SignedOutput.solver,fieldCode]
  have hv : RoutedValues.field.Emits (record (A i j)) (rational (A i j)) :=
    BitRoutine.from_solver he field_eval (field_spec _)
  exact chain (second _ hx) (chain hs hv)

theorem indexed_length :
    (indexed i.val (system A b)).length ≤ 3*(system A b).length + 1 := by
  have hm : m ≤ rational_linear_system_encoding_size A b :=
    (vector_size_ge b).trans (Nat.le_add_left _ _)
  have := hm.trans (size_bounds A b).1
  rw [indexed,List.length_append,SignedSum.frame_size,List.length_replicate]
  omega

def row (n : ℕ) (xs : Bits) := EmitBackMap.collect n fun j ↦ RoutedValues.compute (cell j) xs

theorem uniform (n : ℕ) : ∃ p : Polynomial ℕ, ∀ j : Fin n, ∀ x, (cell j).fuel x = p.eval x := by
  cases n with
  | zero => exact ⟨0,fun j ↦ Fin.elim0 j⟩
  | succ n =>
    obtain ⟨p,hp⟩ := (cell (0 : Fin (n+1))).polynomial
    exact ⟨p,fun j x ↦ by rw [hp]; rfl⟩

theorem row_spec (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (k : Fin m),
    ∃ t, row n (indexed k.val (system U v)) = some (rationals (U k), t) ∧
      t ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := uniform n
  refine ⟨C n * p.comp (3*X+1),?_⟩
  intro m U v k
  rw [eval_mul,eval_C,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_one]
  apply EmitBackMap.collect_spec _ (U k) rational
  intro j
  obtain ⟨t,ht,_,hb⟩ := BitRoutine.measured (cell_spec U v k j)
  rw [hp] at hb
  exact ⟨t,ht,hb.trans (evalMono _ (indexed_length U v k))⟩

end FlatnessBits.RowAccess
