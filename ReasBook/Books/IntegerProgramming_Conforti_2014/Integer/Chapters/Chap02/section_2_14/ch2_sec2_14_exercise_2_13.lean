/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

namespace TriangleMinCut

/-- In K₃ edge i joins the two vertices different from i. Every proper
cut isolates a vertex (possibly on the complement side). -/
def crosses (T : Finset (Fin 3)) :=
  ∀ v : Fin 3, ∃ i ∈ T, i ≠ v

def tree (T : Finset (Fin 3)) :=
  crosses T ∧ ∀ i ∈ T, ¬ crosses (T.erase i)

theorem tree_iff : ∀ T : Finset (Fin 3),
    tree T ↔ T = {0,1} ∨ T = {0,2} ∨ T = {1,2} := by
  unfold tree crosses
  decide

def LP (x : Fin 3 → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ T, tree T → 1 ≤ T.sum x

theorem exercise_2_13 :
    LP (fun _ => 1/2) ∧ (∑ _ : Fin 3, (1/2 : ℝ)) < 2 ∧
      ∀ x, LP x → (∀ i, x i = 0 ∨ x i = 1) → 2 ≤ ∑ i, x i := by
  refine ⟨⟨fun _ => by norm_num [Set.mem_Icc],?_⟩,by norm_num,?_⟩
  · intro T h
    rcases (tree_iff T).mp h with rfl|rfl|rfl <;> norm_num [show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
  · intro x h b
    have h₁ := h.2 {0,1} ((tree_iff _).mpr (by simp))
    have h₂ := h.2 {0,2} ((tree_iff _).mpr (by simp))
    have h₃ := h.2 {1,2} ((tree_iff _).mpr (by simp))
    norm_num [Fin.sum_univ_succ,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide] at h₁ h₂ h₃ ⊢
    rcases b 0 with a|a <;> rcases b 1 with c|c <;> rcases b 2 with d|d <;> linarith

end TriangleMinCut
