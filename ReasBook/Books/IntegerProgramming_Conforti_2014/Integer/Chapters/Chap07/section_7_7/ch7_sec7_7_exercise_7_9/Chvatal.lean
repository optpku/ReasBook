/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_9.Rows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_9.Facet

/-! Exercise 7.9(ii). Both Chapter 5 descriptions are verified on the
same real relaxation: a nonnegative multiplier with integral normal and
an empty upper branch. The strict bound also gives validity on conv(K). -/
open scoped Matrix
open Exercise79
variable {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (ha : ∀ i, 0 < a i) (hb : 0 ≤ b)
    (hc : b < C.sum a ∧ ∀ k ∈ C, (C.erase k).sum a ≤ b)

namespace Exercise79

lemma extension_nonempty (h : 0 ≤ b) (hC : b < C.sum a) :
    (extended_cover_real a C).Nonempty := by
  obtain ⟨i,hi⟩ := Exercise79.nonempty a b C h hC
  exact ⟨i,(mem_extended_cover_real_iff _ _ _).mpr (Or.inl hi)⟩

include ha hb hc

/-- The unrounded row is valid for real, possibly fractional x. -/
theorem strict_sum {x : Fin n → ℝ} (hx : rows a *ᵥ x ≤ rhs n b) :
    (extended_cover_real a C).sum x < (C.card : ℝ) := by
  obtain ⟨u,hu,he,hf⟩ := multiplier a b C ha hb hc
  have h := dotProduct_le_dotProduct_of_nonneg_left hx (show 0 ≤ u from hu.1)
  rw [Matrix.dotProduct_mulVec,he,coverIndicator_dot_eq_sum] at h
  apply h.trans_lt
  have ht := (Int.floor_eq_iff.mp hf).2
  push_cast at ht
  simpa using ht

theorem strict_on_relaxation (x : Fin n → ℝ) (h : a ⬝ᵥ x ≤ b)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 1) :
    (extended_cover_real a C).sum x < (C.card : ℝ) :=
  strict_sum a b C ha hb hc ((rows_iff _ _ _).mpr ⟨h,hhi,hlo⟩)

end Exercise79

include ha hb hc

/-- Part (ii) does not need the order of the weights, j₁, j₂ or ℓ.
In particular, this applies also when every index is in E(C). -/
theorem exercise_7_9_extended_cover_inequality_is_chvatal_real :
    IsChvatalInequality (rows a) (rhs n b)
      (cut (extended_cover_real a C) C (extension_nonempty a b C hb hc.1)) := by
  rw [isChvatalInequality_iff]
  intro x hx
  rw [cut_dot,cut_rhs,cover_inequality_rhs_eq,sub_add_cancel]
  exact strict_sum a b C ha hb hc hx

/-- Validity of the oriented extended cover inequality, on the original hull. -/
theorem exercise_7_9_extended_cover_inequality_valid_real :
    is_valid_inequality (zero_one_knapsack_polytope a b)
      (cover_indicator (extended_cover_real a C)) (cover_inequality_rhs C) := by
  rw [zero_one_knapsack_polytope_eq_convexHull,is_valid_inequality_convexHull_iff]
  intro x hx
  obtain ⟨hbin,hw⟩ := (mem_zero_one_knapsack_set_iff _ _ _).mp hx
  have hbox (i : Fin n) : 0 ≤ x i ∧ x i ≤ 1 := by
    rcases hbin i with h|h <;> simp [h]
  have ht := strict_on_relaxation a b C ha hb hc x hw
    (fun i => (hbox i).1) (fun i => (hbox i).2)
  let S := (extended_cover_real a C).filter fun i => x i = 1
  have hs : (extended_cover_real a C).sum x = (S.card : ℝ) := by
    calc
      _ = ∑ i ∈ S, (1 : ℝ) := by
        unfold S
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        rcases hbin i with h|h <;> simp [h]
      _ = _ := by simp
  rw [coverIndicator_dot_eq_sum,hs,cover_inequality_rhs_eq,le_sub_iff_add_le]
  rw [hs] at ht
  have hh : S.card + 1 ≤ C.card := Nat.succ_le_of_lt (by exact_mod_cast ht)
  exact_mod_cast hh
