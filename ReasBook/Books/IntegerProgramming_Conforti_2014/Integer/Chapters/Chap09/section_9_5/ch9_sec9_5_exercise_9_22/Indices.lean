/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_22

/-! Exercise 9.22, equation (9.16). The two index conventions lead to
different feasible sets. A root with all entries forced to zero suffices
if the triple is allowed to repeat an index. -/

namespace Exercise922

variable {n : ℕ}

theorem distinct_indices_iff (x : Fin n → ℝ) :
    x ∈ exercise_9_22_feasible_set n ↔
      (∀ i, x i = 0 ∨ x i = 1) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → x i + x j + x k ≤ 2 := by
  constructor
  · exact fun hx => ⟨hx.1, fun _ _ _ => triple hx⟩
  · exact fun hx => ⟨hx.1, fun i j k hij hjk =>
      hx.2 i j k hij.ne (hij.trans hjk).ne hjk.ne⟩

def unrestrictedTriples (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ i j k, x i + x j + x k ≤ 2}

theorem unrestricted_eq (n : ℕ) : unrestrictedTriples n = {0} := by
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    funext i
    exact (hx.1 i).resolve_right (by
      intro hi
      have h := hx.2 i i i
      norm_num [hi] at h)
  · rintro (rfl : x = 0)
    simp [unrestrictedTriples]

theorem unrestricted_optimum (n : ℕ) :
    IsGreatest (exercise_9_22_objective '' unrestrictedTriples n) 0 := by
  rw [unrestricted_eq, Set.image_singleton]
  simp [exercise_9_22_objective]

theorem distinct_tree (n : ℕ) (hn : 3 ≤ n) :
    ∃ i j : Fin n, i ≠ j ∧ (tree i j).size = 5 ∧
      IsGreatest (exercise_9_22_objective '' exercise_9_22_feasible_set n) 2 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  exact ⟨i, j, hij, complete_tree hij⟩

end Exercise922
