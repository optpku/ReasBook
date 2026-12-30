/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_2.ch2_sec2_2_definition_2_4.KnapsackSet

namespace BoxKnapsack

open scoped Matrix
noncomputable section

variable {m n : ℕ} (u : Fin n → ℝ)

/-- One item for each point of the bounded integer box. This finite
construction can have exponentially many items. -/
def box := Fintype.piFinset fun j => Finset.Icc (0 : ℤ) ⌊u j⌋

theorem in_box (x : Fin n → ℤ) :
    x ∈ box u ↔ ∀ j, 0 ≤ x j ∧ (x j : ℝ) ≤ u j := by
  simp [box,Fintype.mem_piFinset,Int.le_floor]

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)

def point (i : box u) (j : Fin n) : ℝ := i.val j
def weight (i : box u) : ℝ := by
  classical
  exact if A *ᵥ point u i = b then 1 else 2

def cost (i : box u) := c ⬝ᵥ point u i
def offset := 1 + ∑ i : box u, |cost u c i|
def revenue (y : box u → ℝ) := ∑ i, (offset u c - cost u c i) * y i

theorem exercise_2_5 (y : box u → ℝ) :
    y ∈ zero_one_knapsack_set (weight u A b) 1 ↔
      y = 0 ∨ ∃ i : box u, A *ᵥ point u i = b ∧
        y = Pi.single i 1 ∧ revenue u c y = offset u c - cost u c i ∧ 0 < revenue u c y := by
  classical
  rw [mem_zero_one_knapsack_set_iff]
  constructor
  · rintro ⟨hb,cap⟩
    by_cases hz : y = 0
    · exact Or.inl hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    have one : y i = 1 := (hb i).resolve_left hi
    have lower (j) : 1 ≤ weight u A b j := by unfold weight; split <;> norm_num
    have nn (j) : 0 ≤ weight u A b j * y j := by
      rcases hb j with e|e <;> rw [e] <;> linarith [lower j]
    have ok : A *ᵥ point u i = b := by
      have h := (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)).trans cap
      by_contra ne
      norm_num [weight,ne,one] at h
    have eq : y = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst j; simp [one]
      rw [Pi.single_eq_of_ne e]
      apply (hb j).resolve_right
      intro hj
      have h : ∑ k ∈ ({j,i} : Finset _), weight u A b k * y k ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => nn k)).trans cap
      rw [Finset.sum_pair e,one,hj] at h
      linarith [lower j,lower i]
    have rev : revenue u c y = offset u c - cost u c i := by
      rw [eq]
      simp [revenue,Pi.single_apply]
    refine Or.inr ⟨i,ok,eq,rev,?_⟩
    rw [rev,offset]
    have h : |cost u c i| ≤ ∑ j, |cost u c j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (cost u c j)) (Finset.mem_univ i)
    linarith [le_abs_self (cost u c i)]
  · rintro (rfl|⟨i,ok,rfl,_⟩)
    · simp
    · constructor
      · intro j; rw [Pi.single_apply]; split <;> simp
      · simp [Pi.single_apply,weight,ok]

/-- Reading any optimal knapsack solution either certifies infeasibility
or returns a minimizer in the original integer box. -/
theorem decode_optimum (y : box u → ℝ)
    (hy : y ∈ zero_one_knapsack_set (weight u A b) 1)
    (ho : ∀ z ∈ zero_one_knapsack_set (weight u A b) 1, revenue u c z ≤ revenue u c y) :
    (y = 0 ∧ ∀ i : box u, A *ᵥ point u i ≠ b) ∨
    ∃ i : box u, y = Pi.single i 1 ∧ A *ᵥ point u i = b ∧
      ∀ j : box u, A *ᵥ point u j = b → cost u c i ≤ cost u c j := by
  classical
  have single (j : box u) (hj : A *ᵥ point u j = b) :
      offset u c - cost u c j ≤ revenue u c y ∧ 0 < revenue u c y := by
    have mem : Pi.single j 1 ∈ zero_one_knapsack_set (weight u A b) 1 := by
      rw [mem_zero_one_knapsack_set_iff]
      constructor
      · intro k; rw [Pi.single_apply]; split <;> simp
      · simp [Pi.single_apply,weight,hj]
    have ub := ho _ mem
    constructor
    · simpa [revenue,Pi.single_apply] using ub
    · rcases (exercise_2_5 u A b c _).mp mem with h|⟨_,_,_,_,pos⟩
      · have := congrFun h j
        simp at this
      · exact pos.trans_le ub
  rcases (exercise_2_5 u A b c _).mp hy with h|⟨i,ok,e,rev,_⟩
  · refine Or.inl ⟨h,fun i hi => ?_⟩
    have := (single i hi).2
    simp [h,revenue] at this
  · refine Or.inr ⟨i,e,ok,fun j hj => ?_⟩
    linarith [(single j hj).1]

end
end BoxKnapsack
