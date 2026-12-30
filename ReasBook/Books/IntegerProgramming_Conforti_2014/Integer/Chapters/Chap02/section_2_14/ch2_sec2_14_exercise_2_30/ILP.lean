/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_30.Solver

namespace Crucipixel.Search
open ExclusionIP
variable {m n : ℕ}
abbrev Grid (m n : ℕ) := Fin m × Fin n → ℤ

def flat (x : Board m n) : Grid m n := fun ij => x ij.1 ij.2
def rows (x : Grid m n) : Board m n := fun i j => x (i,j)

@[simp] theorem flat_rows (x : Grid m n) : flat (rows x) = x := rfl

/-- Reading the returned matrix in row order, including empty rows. -/
def read (x : Grid m n) := List.ofFn fun i => List.ofFn (rows x i)

theorem read_shape (x : Grid m n) :
    (read x).length = m ∧ ∀ r ∈ read x, r.length = n := by
  simp [read]

theorem read_cell (x : Grid m n) (i : Fin m) (j : Fin n) :
    ((read x)[i.val]?).bind (fun r => r[j.val]?) = some (x (i,j)) := by
  simp [read,rows]

theorem read_inj {x y : Grid m n} : read x = read y ↔ x = y := by
  constructor
  · intro e
    funext ⟨i,j⟩
    have h := read_cell x i j
    rw [e,read_cell] at h
    exact (Option.some.inj h).symm
  · exact congrArg _

variable (R : Fin m → List ℕ) (C : Fin n → List ℕ)

theorem fits_model (x : Board m n) :
    Fits (pools n R) (pools m C) x ↔ model R C (flat x) := by
  rw [exercise_2_30]
  simp only [Fits,pools_iff,solution]
  exact ⟨fun h => ⟨fun ij => (h.1 ij.1).1 ij.2,fun i => (h.1 i).2,fun j => (h.2 j).2⟩,
    fun h => ⟨fun i => ⟨fun j => h.1 (i,j),h.2.1 i⟩,fun j => ⟨fun i => h.1 (i,j),h.2.2 j⟩⟩⟩

def solveWith (ok : Grid m n → Bool) : Option (Grid m n) :=
  (search (pools n R) (pools m C) (fun x => ok (flat x))).map flat

theorem solveWith_correct (ok : Grid m n → Bool) :
    Correct (fun x => model R C x ∧ ok x = true) (solveWith R C ok) := by
  have h := map_correct flat (search_correct (pools n R) (pools m C) (fun x => ok (flat x)))
  refine (correct_iff ?_).mp h
  intro x
  constructor
  · rintro ⟨b,⟨hb,ho⟩,rfl⟩
    exact ⟨(fits_model ..).mp hb,ho⟩
  · rintro ⟨hx,ho⟩
    exact ⟨rows x,⟨(fits_model ..).mpr hx,ho⟩,rfl⟩

def solve := solveWith R C (fun _ => true)

theorem solve_correct : Correct (model R C) (solve R C) :=
  (correct_iff (fun _ => and_iff_left rfl)).mp (solveWith_correct R C (fun _ => true))

theorem solve_none : solve R C = none ↔ ¬ ∃ x, model R C x := by
  have h := solve_correct R C
  cases e : solve R C with
  | none => rw [e,Correct] at h; exact iff_of_true rfl h
  | some x =>
    rw [e,Correct] at h
    exact iff_of_false (by simp) (fun no => no ⟨_,h⟩)

theorem solve_some {x} (e : solve R C = some x) : model R C x ∧ solution R C x := by
  have h := solve_correct R C
  rw [e,Correct] at h
  exact ⟨h,(exercise_2_30 ..).mp h⟩

/-- Evaluate the very same no-good inequality as in the original ILP. -/
def excludes (y x : Grid m n) : Bool :=
  decide ((1:ℤ) ≤ ∑ ij, if y ij = 0 then x ij else 1-x ij)

theorem excludes_iff (y x : Grid m n) : excludes y x = true ↔ cut y x := by
  simp [excludes,cut]

def other (y : Grid m n) := solveWith R C (excludes y)

theorem other_correct (y) : Correct (fun x => model R C x ∧ cut y x) (other R C y) :=
  (correct_iff (fun x => and_congr_right fun _ => excludes_iff y x)).mp
    (solveWith_correct R C (excludes y))

theorem other_none (y) : other R C y = none ↔ ¬ ∃ x, model R C x ∧ cut y x := by
  have h := other_correct R C y
  cases e : other R C y with
  | none => rw [e,Correct] at h; exact iff_of_true rfl h
  | some x =>
    rw [e,Correct] at h
    exact iff_of_false (by simp) (fun no => no ⟨_,h⟩)

/-- Check the proposed solution itself before testing for another one. -/
def valid (y : Grid m n) : Bool :=
  decide (∀ i j, y (i,j) = 0 ∨ y (i,j) = 1) &&
  decide (∀ i, line (fun j => y (i,j)) = R i) &&
  decide (∀ j, line (fun i => y (i,j)) = C j)

theorem valid_iff (y) : valid R C y = true ↔ solution R C y := by
  simp [valid,solution,Binary,Prod.forall,and_assoc]

def unique (y) := valid R C y && (other R C y).isNone

theorem unique_iff (y) :
    unique R C y = true ↔ solution R C y ∧ ∀ x, solution R C x → x = y := by
  rw [unique,Bool.and_eq_true,valid_iff,Option.isNone_iff_eq_none,other_none]
  exact and_congr_right fun hy => (exercise_2_30_unique R C hy).symm

end Crucipixel.Search
