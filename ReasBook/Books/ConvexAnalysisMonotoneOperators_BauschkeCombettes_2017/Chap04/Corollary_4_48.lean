/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Proposition_4_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Proposition_4_6

open scoped BigOperators

universe u ι

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type ι} [Fintype I]
variable {D : Set E}

/-- Helper for Corollary 4.48: the squared distance from a convex combination to `z` is at most the
convex combination of the squared distances. -/
private lemma norm_sq_sum_smul_sub_le {ω : I → ℝ} (hω : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (v : I → E) (z : E) :
    ‖∑ i, ω i • v i - z‖ ^ 2 ≤ ∑ i, ω i * ‖v i - z‖ ^ 2 := by
  have h := weighted_norm_sq_eq_sum_norm_sq_add_half_pairwise Finset.univ
    (fun i ↦ v i - z) ω hω_sum
  have hsum : ∑ i, ω i • (v i - z) = ∑ i, ω i • v i - z := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hω_sum, one_smul]
  have hnonneg : 0 ≤ ∑ i, ∑ j, ω i * ω j * ‖v i - z - (v j - z)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_pos (hω i) (hω j)).le (sq_nonneg _)
  rw [hsum] at h
  linarith

/-- Corollary 4.48: the finite weighted average of firmly quasinonexpansive operators with a common
fixed point is firmly quasinonexpansive whenever the weights lie in `]0, 1]` and sum to `1`. -/
theorem weightedOperatorAverage_firmly_quasinonexpansive_on
    (ω : I → ℝ) (T : I → D → E)
    (hT : ∀ i, IsFirmlyQuasinonexpansiveOn (T i))
    (hfix : ∃ y : D, ∀ i, T i y = y)
    (hω_mem : ∀ i, ω i ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : ∑ i : I, ω i = 1) :
    IsFirmlyQuasinonexpansiveOn (weightedOperatorAverage ω T) := by
  have hω : ∀ i, 0 < ω i := fun i ↦ (hω_mem i).1
  -- Averaging the defining inequality at a point fixed by every `T i`.
  have havg : ∀ x y : D, (∀ i, T i y = y) →
      ∑ i, ω i * ‖T i x - y‖ ^ 2 + ∑ i, ω i * ‖T i x - x‖ ^ 2 ≤ ‖(x : E) - y‖ ^ 2 := by
    intro x y hy
    calc ∑ i, ω i * ‖T i x - y‖ ^ 2 + ∑ i, ω i * ‖T i x - x‖ ^ 2
        = ∑ i, ω i * (‖T i x - y‖ ^ 2 + ‖(x : E) - T i x‖ ^ 2) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev (x : E), mul_add]
      _ ≤ ∑ i, ω i * ‖(x : E) - y‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hT i x y (hy i)) (hω i).le
      _ = ‖(x : E) - y‖ ^ 2 := by rw [← Finset.sum_mul, hω_sum, one_mul]
  intro x y hy
  obtain ⟨c, hc⟩ := hfix
  -- A fixed point of the average is fixed by every `T i`.
  have hyi : ∀ i, T i y = y := by
    have h₁ := havg y c hc
    have h₂ := norm_sq_sum_smul_sub_le hω hω_sum (fun i ↦ T i y) (c : E)
    rw [← weightedOperatorAverage_apply, hy] at h₂
    have hzero : ∑ i, ω i * ‖T i y - y‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hω i).le (sq_nonneg _))
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hω i).le (sq_nonneg _)).1 hzero i (Finset.mem_univ i)
    have hnorm := (mul_eq_zero.1 hi).resolve_left (hω i).ne'
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hnorm))
  have h₁ := norm_sq_sum_smul_sub_le hω hω_sum (fun i ↦ T i x) (y : E)
  have h₂ := norm_sq_sum_smul_sub_le hω hω_sum (fun i ↦ T i x) (x : E)
  rw [← weightedOperatorAverage_apply] at h₁ h₂
  rw [norm_sub_rev (x : E)]
  linarith [havg x y hyi]

end
