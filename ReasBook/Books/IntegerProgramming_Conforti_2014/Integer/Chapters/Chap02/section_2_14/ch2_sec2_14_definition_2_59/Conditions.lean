/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_59
import Mathlib

/-! Exercise 2.19, items 1–11 and the threshold interpretation of 12.
The hypotheses concern the binary domain only. The selected project set
is defined independently of the linear inequalities. -/
namespace Projects219
open Definition_2_59 Definition_2_59.Project BinaryConstraint Finset
noncomputable section

def Binary (x : Project → ℝ) := ∀ i, x i = 0 ∨ x i = 1
def chosen (x : Project → ℝ) (s : Finset Project) := s.filter fun i => x i = 1
def count (x : Project → ℝ) (s : Finset Project) := (chosen x s).card

variable {x : Project → ℝ}

lemma sum_count (h : Binary x) (s : Finset Project) : ∑ i ∈ s, x i = (count x s : ℝ) := by
  have e (i : Project) : x i = if x i = 1 then 1 else 0 := by
    rcases h i with a|a <;> simp [a]
  calc
    _ = ∑ i ∈ s, if x i = 1 then (1 : ℝ) else 0 := sum_congr rfl (fun i _ => e i)
    _ = _ := by simp [count,chosen]

lemma count_le (x : Project → ℝ) (s) : count x s ≤ s.card := card_filter_le ..

lemma threshold (h : Binary x) (s : Finset Project) (k : ℕ) :
    atLeastImplies k s A x ↔ (k ≤ count x s → x A = 1) := by
  rw [atLeastImplies,sum_count h]
  rcases h A with ha|ha
  · rw [ha,mul_zero]
    have e : (count x s : ℝ) - ((k:ℝ)-1) ≤ 0 ↔ count x s + 1 ≤ k := by
      rw [show (count x s : ℝ) - ((k:ℝ)-1) ≤ 0 ↔ (count x s : ℝ)+1 ≤ k by constructor <;> intro <;> linarith]
      norm_cast
    rw [e]
    simp only [zero_ne_one,imp_false]
    omega
  · rw [ha,mul_one]
    have he : (count x s : ℝ) ≤ s.card := by exact_mod_cast count_le x s
    exact iff_of_true (by linarith) (fun _ => rfl)

theorem item01 (h : Binary x) : atMostOne allProjects x ↔ count x allProjects ≤ 1 := by
  rw [atMostOne,sum_count h]; norm_cast

theorem item02 (h : Binary x) : exactly allProjects 2 x ↔ count x allProjects = 2 := by
  rw [exactly,sum_count h]; norm_cast

theorem item03 (h : Binary x) : implies A B x ↔ (x A = 1 → x B = 1) := by
  rcases h A with ha|ha <;> rcases h B with hb|hb <;> norm_num [implies,ha,hb]

theorem item04 (h : Binary x) : impliesNot A B x ↔ (x A = 1 → x B ≠ 1) := by
  rcases h A with ha|ha <;> rcases h B with hb|hb <;> norm_num [impliesNot,ha,hb]

theorem item05 (h : Binary x) : notImplies A B x ↔ (x A ≠ 1 → x B = 1) := by
  rcases h A with ha|ha <;> rcases h B with hb|hb <;> norm_num [notImplies,ha,hb]

theorem item06 (h : Binary x) : equivalent A B x ↔ (x A = 1 ↔ x B = 1) := by
  rcases h A with ha|ha <;> rcases h B with hb|hb <;> norm_num [equivalent,ha,hb]

theorem item07 (h : Binary x) : impliesBoth A B C x ↔ (x A = 1 → x B = 1 ∧ x C = 1) := by
  rcases h A with ha|ha <;> rcases h B with hb|hb <;> rcases h C with hc|hc <;>
    norm_num [impliesBoth,ha,hb,hc]

theorem item08 (h : Binary x) : impliesOneOf A B C x ↔ (x A = 1 → x B = 1 ∨ x C = 1) := by
  rcases h A with ha|ha <;> rcases h B with hb|hb <;> rcases h C with hc|hc <;>
    norm_num [impliesOneOf,ha,hb,hc]

theorem item09 (h : Binary x) : eitherImplies B C A x ↔ (x B = 1 ∨ x C = 1 → x A = 1) := by
  rcases h A with ha|ha <;> rcases h B with hb|hb <;> rcases h C with hc|hc <;>
    norm_num [eitherImplies,ha,hb,hc]

theorem item10 (h : Binary x) :
    atLeastImplies 2 projectsBC A x ↔ (x B = 1 ∧ x C = 1 → x A = 1) := by
  have e : ∑ i ∈ projectsBC, x i = x B + x C := by simp [projectsBC]
  have size : projectsBC.card = 2 := by decide
  rw [atLeastImplies,e,size]
  rcases h A with ha|ha <;> rcases h B with hb|hb <;> rcases h C with hc|hc <;>
    norm_num [ha,hb,hc]

theorem item11 (h : Binary x) :
    atLeastImplies 2 projectsBCDE A x ↔ (2 ≤ count x projectsBCDE → x A = 1) :=
  threshold h _ _

theorem item12_threshold (h : Binary x) (m : ℕ) :
    atLeastImplies m projectsBCDEFGH A x ↔ (m ≤ count x projectsBCDEFGH → x A = 1) :=
  threshold h _ _

end
end Projects219
