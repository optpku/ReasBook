/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_59.Conditions

/-! Item 12 retains both parameters in the printed sentence.
No auxiliary decision variables are needed for the exact-count branch. -/
namespace Projects219
open Definition_2_59 Definition_2_59.Project BinaryConstraint Finset
noncomputable section

variable {x : Project → ℝ}

/-- Reading n as the number of candidate projects. The printed list has
seven entries. The generic threshold also works on any specified sublist. -/
theorem item12_pool (h : Binary x) (s : Finset Project) (m : ℕ) :
    (∑ i ∈ s, x i) - ((m:ℝ)-1) ≤ ((s.card:ℝ)-((m:ℝ)-1))*x A ↔
      (m ≤ count x s → x A = 1) := threshold h s m

theorem pool_size : projectsBCDEFGH.card = 7 := by decide

/-- For each m-element selection T forbid exactly that pattern when
A is absent. The displayed expression is linear in the eight variables. -/
def exactCuts (m : ℕ) (s : Finset Project) (x : Project → ℝ) :=
  ∀ T ⊆ s, T.card = m →
    2*(∑ i ∈ T, x i) - (∑ i ∈ s, x i) - (m:ℝ) + 1 ≤ x A

theorem exact_iff (h : Binary x) (m : ℕ) (s : Finset Project) :
    exactCuts m s x ↔ (count x s = m → x A = 1) := by
  constructor
  · intro he hk
    have ht : chosen x s ⊆ s := filter_subset _ _
    have ha := he (chosen x s) ht hk
    have hz : ∑ i ∈ chosen x s, x i = (count x s : ℝ) := by
      calc
        _ = ∑ _ ∈ chosen x s, (1:ℝ) := sum_congr rfl fun _ e => (mem_filter.mp e).2
        _ = _ := by simp [count]
    rw [hz,sum_count h,hk] at ha
    rcases h A with e|e
    · linarith
    · exact e
  · intro he T ht hm
    have h1 := count_le x T
    have h2 : count x T ≤ count x s := card_le_card (filter_subset_filter _ ht)
    rw [sum_count h,sum_count h]
    rcases h A with e|e
    · have ne : count x s ≠ m := fun eq => zero_ne_one (e.symm.trans (he eq))
      have g : 2 * (count x T : ℝ)+1 ≤ (count x s : ℝ)+m := by
        exact_mod_cast (show 2 * count x T + 1 ≤ count x s + m by omega)
      linarith
    · have g : 2 * (count x T : ℝ) ≤ (count x s : ℝ)+m := by
        exact_mod_cast (show 2 * count x T ≤ count x s + m by omega)
      linarith

def literal (m n : ℕ) (x : Project → ℝ) :=
  exactCuts m projectsBCDEFGH x ∧ atLeastImplies (n+1) projectsBCDEFGH A x

/-- Literal disjunction: exactly m, or strictly more than n. -/
theorem item12_literal (h : Binary x) (m n : ℕ) :
    literal m n x ↔
      (count x projectsBCDEFGH = m ∨ n < count x projectsBCDEFGH → x A = 1) := by
  rw [literal,exact_iff h,threshold h]
  exact ⟨fun e k => k.elim e.1 e.2,fun e => ⟨fun j => e (.inl j),fun j => e (.inr j)⟩⟩

/-- If both clauses are interpreted as lower thresholds, their disjunction
is a single threshold, with the strict clause starting at n+1. -/
theorem item12_threshold_union (h : Binary x) (m n : ℕ) :
    atLeastImplies (min m (n+1)) projectsBCDEFGH A x ↔
      (m ≤ count x projectsBCDEFGH ∨ n < count x projectsBCDEFGH → x A = 1) := by
  rw [threshold h,min_le_iff]
  rfl

theorem coincident (h : Binary x) (m : ℕ) :
    literal m m x ↔ atLeastImplies m projectsBCDEFGH A x := by
  rw [item12_literal h,item12_threshold h]
  have aux (k : ℕ) : k = m ∨ m < k ↔ m ≤ k := by omega
  rw [aux]

def three (i : Project) : ℝ := if i ∈ [B,C,D] then 1 else 0

lemma three_binary : Binary three := by
  intro i; unfold three; split <;> simp

lemma three_count : count three projectsBCDEFGH = 3 := by
  have h := sum_count three_binary projectsBCDEFGH
  have e : ∑ i ∈ projectsBCDEFGH, three i = 3 := by
    norm_num [projectsBCDEFGH,three]
    norm_cast
  exact_mod_cast h.symm.trans e

theorem different :
    (literal 2 4 three ∧ ¬ atLeastImplies 2 projectsBCDEFGH A three) ∧
    (atLeastImplies 4 projectsBCDEFGH A three ∧ ¬ literal 4 1 three) := by
  rw [item12_literal three_binary,item12_literal three_binary,
    item12_threshold three_binary,item12_threshold three_binary,three_count]
  norm_num [three]; decide

end
end Projects219
