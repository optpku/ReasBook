/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_5
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_2.ch1_sec1_2_1_algorithm_1_2.Transition

/-! Exercise 1.5. Each step selects one occurrence in the active list.
The LP bound belongs only to that occurrence. -/
namespace Relative15
open MilpBranchAndBound
variable {m n r : ℕ}

/-- Keep exact pruning even for negative node values. Above 100%, use
the stronger 100% rule, which does not reverse the order on bounds. -/
noncomputable def cut (p u : ℝ) := min u (max 0 (1-p/100) * u)

theorem cut_mono (p : ℝ) : Monotone (cut p) :=
  fun _ _ h => min_le_min h (mul_le_mul_of_nonneg_left h (le_max_left ..))

theorem cut_le (p u : ℝ) : cut p u ≤ u := min_le_left ..

theorem ordinary {p : ℝ} (hp : p ≤ 100) (u z : ℝ) :
    cut p u ≤ z ↔ u ≤ z ∨ branch_and_bound_relative_gap_step p z u := by
  rw [cut,max_eq_right (by linarith : 0 ≤ 1-p/100),min_le_iff]
  rfl

theorem above {p : ℝ} (hp : 100 ≤ p) (u : ℝ) : cut p u = min u 0 := by
  rw [cut,max_eq_left (by linarith : 1-p/100 ≤ 0),zero_mul]

theorem first (p u : ℝ) : ¬ ((cut p u : WithBot ℝ) ≤ ⊥) := by simp

theorem positive_cut {p z : ℝ} (hp : 0 ≤ p) (hz : 0 < z) :
    cut p z = max 0 (1-p/100) * z := by
  have h : max 0 (1-p/100) ≤ 1 := max_le zero_le_one (by linarith)
  exact min_eq_right (mul_le_of_le_one_left hz.le h)

abbrev Node (n r : ℕ) := Set (MixedRealPoint n r)

variable (P : MixedIntegerLinearProgram m n r) (p : ℝ)

def Solved (N : Node n r) (x : MixedRealPoint n r) :=
  x ∈ N ∧ IsGreatest (P.objectiveValue '' N) (P.objectiveValue x)

/-- Steps 2–5. The prefix and suffix are arbitrary. No update is allowed
after a successful local bound test. Children can be placed in any order. -/
inductive Step : State n r → State n r → Prop where
  | empty (a b : List (Node n r)) (L o) :
      Step ⟨a ++ ∅ :: b,L,o⟩ ⟨a ++ b,L,o⟩
  | prune (a b : List (Node n r)) (L o N x)
      (solved : Solved P N x) (stop : (cut p (P.objectiveValue x) : WithBot ℝ) ≤ L) :
      Step ⟨a ++ N :: b,L,o⟩ ⟨a ++ b,L,o⟩
  | update (a b : List (Node n r)) (L o N x)
      (solved : Solved P N x) (go : L < (cut p (P.objectiveValue x) : WithBot ℝ))
      (feasible : x ∈ P.feasibleSet) :
      Step ⟨a ++ N :: b,L,o⟩ ⟨a ++ b,P.objectiveValue x,some x⟩
  | branch (a b : List (Node n r)) (L o N x children next)
      (solved : Solved P N x) (go : L < (cut p (P.objectiveValue x) : WithBot ℝ))
      (fractional : x ∉ P.feasibleSet) (valid : admissibleChildren P N x children)
      (order : List.Perm next (children ++ a ++ b)) :
      Step ⟨a ++ N :: b,L,o⟩ ⟨next,L,o⟩

def Consistent (s : State n r) :=
  incumbentSpec P.feasibleSet P.integerObjective P.continuousObjective s.lowerBound s.incumbent

/-- Every feasible point is either still in an active node or already
accounted for. This does not require an optimum to exist. -/
def Covered (s : State n r) :=
  ∀ y ∈ P.feasibleSet, (cut p (P.objectiveValue y) : WithBot ℝ) ≤ s.lowerBound ∨
    ∃ N ∈ s.activeNodes, y ∈ N

theorem start : Consistent P (initial P.lpRelaxation ⊥ none) ∧
    Covered P p (initial P.lpRelaxation ⊥ none) := by
  refine ⟨incumbentSpec_none_iff.mpr rfl,fun y hy => .inr ?_⟩
  exact ⟨P.lpRelaxation,by simp,P.feasibleSet_subset_lpRelaxation hy⟩

variable {P p} {s t : State n r}

theorem increases (h : Step P p s t) : s.lowerBound ≤ t.lowerBound := by
  cases h with
  | update a b L o N x solved go feasible =>
      exact go.le.trans (WithBot.coe_le_coe.mpr (cut_le ..))
  | _ => exact le_rfl

theorem consistent (h : Step P p s t) (hs : Consistent P s) : Consistent P t := by
  cases h with
  | update a b L o N x solved go feasible =>
      exact incumbentSpec_some_iff.mpr ⟨feasible,rfl⟩
  | _ => exact hs

theorem local_bound {N : Node n r} {x y} (solved : Solved P N x) (hy : y ∈ N) :
    (cut p (P.objectiveValue y) : WithBot ℝ) ≤ cut p (P.objectiveValue x) :=
  WithBot.coe_le_coe.mpr (cut_mono p (solved.2.2 ⟨y,hy,rfl⟩))

lemma split_mem {α : Type*} {u v : α} {a b : List α} (h : u ∈ a ++ v :: b) :
    u = v ∨ u ∈ a ++ b := by
  simp only [List.mem_append,List.mem_cons] at *
  tauto

theorem covered (h : Step P p s t) (hs : Covered P p s) : Covered P p t := by
  intro y hy
  rcases hs y hy with old | ⟨U,hu,hyu⟩
  · exact .inl (old.trans (increases h))
  cases h with
  | empty a b L o =>
      rcases split_mem hu with rfl | keep
      · exact False.elim hyu
      exact .inr ⟨U,keep,hyu⟩
  | prune a b L o N x solved stop =>
      rcases split_mem hu with rfl | keep
      · exact .inl ((local_bound solved hyu).trans stop)
      exact .inr ⟨U,keep,hyu⟩
  | update a b L o N x solved go feasible =>
      rcases split_mem hu with rfl | keep
      · exact .inl ((local_bound solved hyu).trans (WithBot.coe_le_coe.mpr (cut_le ..)))
      exact .inr ⟨U,keep,hyu⟩
  | branch a b L o N x children next solved go fractional valid order =>
      right
      rcases split_mem hu with rfl | keep
      · obtain ⟨C,hC,hCy⟩ := valid.2.2.2 y hy hyu
        exact ⟨C,order.mem_iff.mpr (by simp [hC]),hCy⟩
      exact ⟨U,order.mem_iff.mpr (by rw [List.append_assoc]; exact List.mem_append_right _ keep),hyu⟩

end Relative15
