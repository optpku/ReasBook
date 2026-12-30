/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_2.ch2_sec2_2_definition_2_4.Cover

namespace KnapsackExamples

def P : Set (Fin 4 → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, 2 * x i ≤ 3}

def PC : Set (Fin 4 → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ C, IsMinimalKnapsackCover (fun _ : Fin 4 => 2) 3 C → ∑ i ∈ C, x i ≤ C.card - (1 : ℝ)}

theorem exercise_2_2 : (P \ PC).Nonempty ∧ (PC \ P).Nonempty := by
  constructor
  · refine ⟨![3/4,3/4,0,0],⟨?_,?_⟩,?_⟩
    · intro i; fin_cases i <;> norm_num [Set.mem_Icc]
    · norm_num [Fin.sum_univ_succ]
    · intro h
      have pair : IsMinimalKnapsackCover (fun _ : Fin 4 => 2) 3 {0,1} := by
        rw [isMinimalKnapsackCover_iff, isKnapsackCover_iff]
        decide
      have := h.2 _ pair
      norm_num at this
  · refine ⟨fun _ => 1/2, ⟨fun _ => by norm_num [Set.mem_Icc],?_⟩,?_⟩
    · intro C h
      have hC := h.sum_gt_capacity
      simp at hC
      have hc : (2 : ℝ) ≤ C.card := by exact_mod_cast (show 2 ≤ C.card by omega)
      simp only [Finset.sum_const,nsmul_eq_mul]
      linarith
    · intro h
      have := h.2
      norm_num at this

/-- The disjoint pairs 01 and 23 form a clutter. Any weights realizing
both as minimal covers would force one of the cross pairs to be overweight. -/
def pairs : Set (Finset (Fin 4)) := {{0,1},{2,3}}

theorem exercise_2_4 :
    IsAntichain (· ⊆ ·) pairs ∧
    ¬ ∃ (w : Fin 4 → ℝ) (b : ℝ), ∀ C : Finset (Fin 4),
      C ∈ pairs ↔ b < C.sum w ∧ ∀ j ∈ C, (C.erase j).sum w ≤ b := by
  constructor
  · intro A ha B hb
    change A ≠ B → ¬ A ⊆ B
    simp [pairs] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide
  · rintro ⟨w,b,h⟩
    have h1 := (h {0,1}).mp (by simp [pairs])
    have h2 := (h {2,3}).mp (by simp [pairs])
    have h3 := mt (h {0,2}).mpr (by simp [pairs]; decide)
    have h4 := mt (h {1,3}).mpr (by simp [pairs]; decide)
    simp at h1 h2 h3 h4
    grind

end KnapsackExamples
