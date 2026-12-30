/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_27

namespace Crucipixel

open ExclusionIP

/-- Count consecutive black cells. A white cell ends a nonempty block,
and extra white cells do not create blocks of length zero. -/
def runs : ℕ → List ℤ → List ℕ
  | 0, [] => []
  | k+1, [] => [k+1]
  | k, x :: xs =>
    if x = 1 then runs (k+1) xs
    else if k = 0 then runs 0 xs else k :: runs 0 xs

def line {n : ℕ} (x : Fin n → ℤ) := runs 0 (List.ofFn x)

variable {m n : ℕ} (R : Fin m → List ℕ) (C : Fin n → List ℕ)

/-- Fixed row/column patterns are the indices of the inequalities.
The same variable occurs in the row and column containing each cell. -/
def model (x : Fin m × Fin n → ℤ) :=
  Binary x ∧
  (∀ i, system (fun p : Fin n → ℤ => line p ≠ R i) (fun j => x (i,j))) ∧
  (∀ j, system (fun p : Fin m → ℤ => line p ≠ C j) (fun i => x (i,j)))

def solution (x : Fin m × Fin n → ℤ) :=
  Binary x ∧ (∀ i, line (fun j => x (i,j)) = R i) ∧
    (∀ j, line (fun i => x (i,j)) = C j)

theorem exercise_2_30 (x : Fin m × Fin n → ℤ) : model R C x ↔ solution R C x := by
  simp only [model,solution,system_iff,ne_eq,not_not]
  exact ⟨fun h => ⟨h.1,fun i => (h.2.1 i).2,fun j => (h.2.2 j).2⟩,
    fun h => ⟨h.1,fun i => ⟨fun j => h.1 (i,j),h.2.1 i⟩,fun j => ⟨fun i => h.1 (i,j),h.2.2 j⟩⟩⟩

theorem exercise_2_30_unique {y} (hy : solution R C y) :
    (∀ x, solution R C x → x = y) ↔ ¬ ∃ x, model R C x ∧ cut y x := by
  constructor
  · rintro h ⟨x,hx,ne⟩
    have sol := (exercise_2_30 R C x).mp hx
    exact (cut_iff sol.1 hy.1).mp ne (h x sol)
  · intro h x hx
    exact by_contra fun ne => h ⟨x,(exercise_2_30 R C x).mpr hx,(cut_iff hx.1 hy.1).mpr ne⟩

/-- The text specifies column 10 independently of the diagram. -/
theorem column_ten : runs 0 [1,1,1,1,1,1,0,0,1,1] = [6,2] := by decide

end Crucipixel
