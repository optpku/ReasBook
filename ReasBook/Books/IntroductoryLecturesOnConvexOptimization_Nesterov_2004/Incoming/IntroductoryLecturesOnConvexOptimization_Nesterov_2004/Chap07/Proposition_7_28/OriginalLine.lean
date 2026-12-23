/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Proposition_7_28

/-!
# Pointwise uniqueness does not suffice for the old line derivative

On the isolated point 0 the penalty is zero. On the ray (1,∞) it is
(x-1)². Every tilt has a unique maximizer, but the maximizers jump
from 0 to the ray as the tilt becomes positive.
-/

noncomputable section
namespace LineArgmax
open Filter Topology Set

private def P : Set ℝ := {x | x = 0 ∨ 1 < x}
private def F (x : ℝ) := if x = 0 then 0 else (x-1)^2
private def one : {r : ℝ // 0 < r} := ⟨1, by norm_num⟩
private def pick (s : StrongDual ℝ ℝ) := if 0 < s 1 then 1 + s 1/2 else 0
private def dual := InnerProductSpace.toDual ℝ ℝ

private theorem pair (s : StrongDual ℝ ℝ) (x : ℝ) : s x = x * s 1 := by
  simpa using (map_smul s x (1:ℝ))

private theorem active (s : StrongDual ℝ ℝ) : pick s ∈ Argmaxβ P F one s := by
  rw [argmaxBeta_iff_score]
  by_cases h : 0 < s 1
  · rw [pick, if_pos h]
    refine ⟨Or.inr (by linarith), ?_⟩
    intro y hy
    have hn : 1 + s 1/2 ≠ 0 := by linarith
    rcases hy with rfl | hy
    · rw [pair s (1 + _)]
      simp only [F, if_true, if_neg hn, one, map_zero]
      nlinarith
    · rw [pair s y, pair s (1 + _)]
      simp only [F, if_neg (show y ≠ 0 by linarith), if_neg hn, one]
      nlinarith [sq_nonneg (y-1-s 1/2)]
  · rw [pick, if_neg h]
    refine ⟨Or.inl rfl, ?_⟩
    intro y hy
    rcases hy with rfl | hy
    · exact le_rfl
    rw [pair s y]
    simp only [F, if_neg (show y ≠ 0 by linarith), if_true, one, map_zero]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ y) (le_of_not_gt h)]

private theorem unique (s : StrongDual ℝ ℝ) (y : ℝ) (h : y ∈ Argmaxβ P F one s) :
    y = pick s := by
  obtain ⟨hy, hm⟩ := (argmaxBeta_iff_score P _ _).mp h
  have hl := hm (pick s) (((argmaxBeta_iff_score P _ _).mp (active s)).1)
  by_cases hs : 0 < s 1
  · rw [pick, if_pos hs] at hl ⊢
    have hn : 1 + s 1/2 ≠ 0 := by linarith
    rw [pair s (1 + _), pair s y] at hl
    rcases hy with rfl | hy
    · simp only [F, if_neg hn, if_true, one] at hl
      nlinarith
    simp only [F, if_neg (show y ≠ 0 by linarith), if_neg hn, one] at hl
    by_contra hh
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hh)]
  · rw [pick, if_neg hs] at hl ⊢
    rcases hy with rfl | hy
    · rfl
    rw [pair s y] at hl
    simp only [F, if_neg (show y ≠ 0 by linarith), if_true, one, map_zero] at hl
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ y) (le_of_not_gt hs),
      sq_pos_of_pos (sub_pos.mpr hy)]

private theorem value (t : ℝ) (ht : 0 < t) : t ≤ Uβ P F 0 one (dual t) := by
  have h : dual t 1 = t := by simp [dual, InnerProductSpace.toDual_apply_apply]
  have he : pick (dual t) = 1 + t/2 := by simp [pick, h, ht]
  rw [supportFunctionApproximation_value_eq_of_memArgmax _ _ _ _ (active _), he, sub_zero,
    pair _ (1 + _), h]
  simp only [F, if_neg (show 1 + t/2 ≠ 0 by linarith), if_true, one]
  nlinarith

theorem not_lineSliceHasDerivAt_zero_support :
    ¬ ∀ (hatP : Set ℝ) (G : ℝ → ℝ) (x0 : ℝ) (β : {r : ℝ // 0 < r})
      (uStar : StrongDual ℝ ℝ → ℝ), (∀ s, uStar s ∈ Argmaxβ hatP G β s) →
      (∀ s, ∀ u ∈ Argmaxβ hatP G β s, u = uStar s) →
      ∀ t d : ℝ, HasDerivAt (fun α : ℝ => Uβ hatP G x0 β (dual (t + α • d)))
        (inner ℝ (uStar (dual t) - x0) d) 0 := by
  intro h
  have hd := h P F 0 one pick active unique 0 1
  have hp : pick (dual 0) = 0 := by simp [pick]
  have hz : Uβ P F 0 one (dual 0) = 0 := by
    rw [supportFunctionApproximation_value_eq_of_memArgmax _ _ _ _ (active _), hp]
    simp
  simp only [smul_eq_mul, mul_one, zero_add, hp, sub_zero, inner_zero_left] at hd
  have hb : (1:ℝ) ≤ 0 := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp only [zero_add, hz, sub_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht', mul_one]
    exact value _ ht'
  norm_num at hb

end LineArgmax
