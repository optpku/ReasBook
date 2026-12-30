/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnProgram

/-! Identify the selected records with the actual matrix column. -/
namespace FlatnessBits.ColumnSelection
open ColumnMachine FramePair
variable {α : Type} {m d : ℕ}

def atCol (k i : ℕ) : Bool := decide (i = k)
def dropAll (_ : ℕ) := false

theorem empty (f : ℕ → Bool) (xs : List α) (i : ℕ)
    (h : ∀ j, i ≤ j → f j = false) : select f i xs = [] := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [select,h i le_rfl,ih (i+1) (fun j hj ↦ h j (by omega))]
    rfl

theorem one (xs : List α) (i k : ℕ) :
    select (atCol (i+k)) i xs = xs[k]?.toList := by
  induction xs generalizing i k with
  | nil => simp [select]
  | cons x xs ih =>
    cases k with
    | zero =>
      rw [select,empty _ xs _ (by intro j hj; simp [atCol]; omega)]
      simp [atCol]
    | succ k =>
      rw [select,if_neg (by simp [atCol]),List.nil_append,
        show i + (k+1) = i+1+k by omega,ih,List.getElem?_cons_succ]

theorem vector (v : Fin d → α) (j : Fin d) :
    select (atCol j.val) 0 (List.ofFn v) = [v j] := by
  have h := one (List.ofFn v) 0 j.val
  rw [Nat.zero_add,List.getElem?_eq_getElem (by simp),List.getElem_ofFn] at h
  exact h

def column (A : Matrix (Fin m) (Fin d) ℚ) (j : Fin d) :=
  List.ofFn (fun i ↦ A i j)

theorem extract (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (j : Fin d) :
    ColumnProgram.output (atCol j.val) false ⟨m,d,A,b⟩ = pack record (column A j) := by
  have he (xs : List (Fin d → ℚ)) :
      chosen (atCol j.val) record xs = pack record (xs.map (fun v ↦ v j)) := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      simp only [chosen,List.flatMap_cons,vector,pack,List.flatMap_nil,List.append_nil,
        List.map_cons] at *
      rw [ih]
  simp only [ColumnProgram.output,output,ColumnInput.rowsOf,he,Bool.false_eq_true,if_false,
    List.append_nil,List.map_ofFn,column,Function.comp_def]

theorem right (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    ColumnProgram.output dropAll true ⟨m,d,A,b⟩ = pack record (List.ofFn b) := by
  have he (xs : List (Fin d → ℚ)) : chosen dropAll record xs = [] := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      rw [chosen,List.flatMap_cons,empty dropAll _ _ (fun _ _ ↦ rfl)]
      exact ih
  simp only [ColumnProgram.output,output,he,if_true,List.nil_append,ColumnInput.rhsOf]

theorem produces (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (j : Fin d) :
    (ColumnProgram.solver d (atCol j.val) false).Produces (system A b)
      (pack record (column A j)) := by
  rw [← extract A b]
  exact ColumnProgram.produces _ _ ⟨m,d,A,b⟩

theorem rhs_produces (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    (ColumnProgram.solver d dropAll true).Produces (system A b) (pack record (List.ofFn b)) := by
  rw [← right A b]
  exact ColumnProgram.produces _ _ ⟨m,d,A,b⟩

end FlatnessBits.ColumnSelection
