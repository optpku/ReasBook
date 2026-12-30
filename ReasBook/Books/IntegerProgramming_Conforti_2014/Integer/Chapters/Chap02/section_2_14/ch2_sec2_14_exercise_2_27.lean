/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_6.ch2_sec2_6_definition_2_32.Sudoku

namespace ExclusionIP

variable {ι : Type} [Fintype ι]

def Binary (x : ι → ℤ) := ∀ i, x i = 0 ∨ x i = 1

/-- Each fixed pattern y contributes one affine inequality in x. -/
def cut (y x : ι → ℤ) : Prop :=
  1 ≤ ∑ i, if y i = 0 then x i else 1 - x i

theorem cut_iff {x y : ι → ℤ} (hx : Binary x) (hy : Binary y) :
    cut y x ↔ x ≠ y := by
  constructor
  · rintro h rfl
    have hz (i) : (if x i = 0 then x i else 1 - x i) = 0 := by
      rcases hx i with e|e <;> simp [e]
    simp [cut,hz] at h
  · intro hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have pos (j) : 0 ≤ (if y j = 0 then x j else 1 - x j) := by
      split <;> have := hx j <;> omega
    have hi' : (if y i = 0 then x i else 1 - x i) = 1 := by
      have := hx i
      have := hy i
      split <;> omega
    exact hi'.symm.le.trans (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i))

def system (bad : (ι → ℤ) → Prop) (x : ι → ℤ) :=
  Binary x ∧ ∀ y, Binary y → bad y → cut y x

theorem finite_rows (bad : (ι → ℤ) → Prop) :
    {y | Binary y ∧ bad y}.Finite := by
  apply (Set.finite_range (fun b : ι → Bool => fun i => if b i then (1 : ℤ) else 0)).subset
  intro y hy
  refine ⟨fun i => decide (y i = 1),?_⟩
  funext i
  rcases hy.1 i with e|e <;> simp [e]

theorem system_iff (bad : (ι → ℤ) → Prop) (x : ι → ℤ) :
    system bad x ↔ Binary x ∧ ¬ bad x := by
  constructor
  · rintro ⟨h,r⟩
    exact ⟨h,fun b => (cut_iff h h).mp (r x h b) rfl⟩
  · rintro ⟨h,b⟩
    exact ⟨h,fun y hy by' => (cut_iff h hy).mpr (fun e => b (e.symm ▸ by'))⟩

theorem exercise_2_27_a (x : Fin 4 → ℤ) :
    Binary x ∧ cut ![0,1,1,0] x ↔ Binary x ∧ x ≠ ![0,1,1,0] :=
  and_congr_right fun h => cut_iff h (by intro i; fin_cases i <;> decide)

theorem exercise_2_27_b (x : Fin 6 → ℤ) :
    Binary x ∧ cut ![0,1,1,0,1,1] x ∧ cut ![0,1,0,1,1,0] x ∧ cut ![1,1,1,1,1,1] x ↔
    Binary x ∧ x ≠ ![0,1,1,0,1,1] ∧ x ≠ ![0,1,0,1,1,0] ∧ x ≠ ![1,1,1,1,1,1] := by
  apply and_congr_right
  intro h
  refine and_congr (cut_iff h ?_) (and_congr (cut_iff h ?_) (cut_iff h ?_)) <;>
    intro i <;> fin_cases i <;> decide

theorem exercise_2_27_c (x : Fin 6 → ℤ) :
    system (fun y => y 0 + y 1 + y 2 = 2 ∧ y 3 + y 4 + y 5 = 1) x ↔
    Binary x ∧ ¬ (x 0 + x 1 + x 2 = 2 ∧ x 3 + x 4 + x 5 = 1) := system_iff _ _

theorem exercise_2_27_d {n : ℕ} (x : Fin n → ℤ) :
    system (fun y => Odd (∑ i, y i)) x ↔ Binary x ∧ Even (∑ i, x i) := by
  rw [system_iff, Int.not_odd_iff_even]

theorem exercise_2_27_e {n : ℕ} (x : Fin n → ℤ) :
    system (fun y => Even (∑ i, y i)) x ↔ Binary x ∧ Odd (∑ i, x i) := by
  rw [system_iff, Int.not_even_iff_odd]

def flat (x : Fin 9 → Fin 9 → Fin 9 → ℤ) (p : Fin 9 × Fin 9 × Fin 9) :=
  x p.1 p.2.1 p.2.2

theorem exercise_2_29 {clues : Fin 9 → Fin 9 → Option (Fin 9)}
    {y} (hy : y ∈ Sudoku.feasibleSet clues) :
    (∀ x ∈ Sudoku.feasibleSet clues, x = y) ↔
    ¬ ∃ x ∈ Sudoku.feasibleSet clues, cut (flat y) (flat x) := by
  have hb : Binary (flat y) := fun _ => Sudoku.feasible_binary hy _ _ _
  constructor
  · rintro hu ⟨x,hx,h⟩
    rw [hu x hx] at h
    exact (cut_iff hb hb).mp h rfl
  · intro h x hx
    by_contra hne
    apply h
    refine ⟨x,hx,(cut_iff (fun _ => Sudoku.feasible_binary hx _ _ _) hb).mpr ?_⟩
    intro e
    exact hne (by funext i j k; exact congrFun e (i,j,k))

end ExclusionIP
