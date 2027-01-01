/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

open Filter Topology Asymptotics
noncomputable section
namespace BFGS.Sextic

/-- The index j of t refers to the pair starting at iteration 2j. -/
structure Pairs (E t : ℕ → ℝ) (m : ℕ → ℕ) : Prop where
  positive : ∀ k, 0 < E k
  init : t 0 / 2 ≤ E 0
  small : E 0 ≤ 1 / 4
  level : ∀ j, 0 < t j ∧ t j ≤ 9 / 8
  high : ∀ i, 2 / 3 ≤ t (m i)
  low : ∀ j, j ∉ Set.range m → t (j + 1) / 8 ≤ t j ∧ t j ≤ t (j + 1) / 2
  odd : ∀ j, t j * E (2 * j) ^ 3 / 2 ≤ E (2 * j + 1) ∧ E (2 * j + 1) ≤ 2 * t j * E (2 * j) ^ 3
  even : ∀ j, E (2 * j + 1) * E (2 * j) ^ 3 / 2 ≤ E (2 * j + 2) ∧ E (2 * j + 2) ≤ 2 * E (2 * j + 1) * E (2 * j) ^ 3

namespace Pairs
variable {E t : ℕ → ℝ} {m : ℕ → ℕ} (h : Pairs E t m)
include h

theorem level_bound (j : ℕ) : t (j + 1) ≤ 8 * t j := by
  by_cases hj : j ∈ Set.range m
  · obtain ⟨i, rfl⟩ := hj
    linarith [h.high i, (h.level (m i + 1)).2]
  · linarith [(h.low j hj).1]

theorem next_upper (j : ℕ) : E (2 * j + 1) ≤ 3 * E (2 * j) ^ 3 := by
  have := h.positive (2 * j)
  refine (h.odd j).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [(h.level j).2]

theorem step (k : ℕ) : E k ≤ 1 / 4 ∧ E (k + 1) ≤ E k / 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hs (i : ℕ) (hi : i ≤ k) : E i ≤ 1 / 4 := by
      cases i with
      | zero => exact h.small
      | succ i =>
        obtain ⟨a, b⟩ := ih i (by omega)
        linarith
    refine ⟨hs k le_rfl, ?_⟩
    let j := k / 2
    have hk : k = 2 * j ∨ k = 2 * j + 1 := by unfold j; omega
    have hl := hs (2 * j) (by omega)
    have hp := h.positive (2 * j)
    have hq : E (2 * j) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by gcongr
    have hc : E (2 * j) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by gcongr
    rcases hk with hk|hk
    · rw [hk]
      nlinarith [h.next_upper j, mul_le_mul_of_nonneg_right hq hp.le]
    · rw [hk]
      nlinarith [(h.even j).2, mul_le_mul_of_nonneg_left hc (h.positive (2 * j + 1)).le,
        h.positive (2 * j + 1)]

theorem zero : Tendsto E atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1 : ℝ) / 2 < 1)
  filter_upwards with k
  simp only [Real.norm_eq_abs, abs_of_pos (h.positive _)]
  linarith [(h.step k).2]

theorem even_bounds (j : ℕ) :
    t j * E (2 * j) ^ 6 / 4 ≤ E (2 * j + 2) ∧ E (2 * j + 2) ≤ 6 * E (2 * j) ^ 6 := by
  have hp := pow_nonneg (h.positive (2 * j)).le 3
  constructor
  · linarith [(h.even j).1, mul_le_mul_of_nonneg_right (h.odd j).1 hp]
  · linarith [(h.even j).2, mul_le_mul_of_nonneg_right (h.next_upper j) hp]

set_option maxHeartbeats 450000 in
theorem odd_upper (j : ℕ) : E (2 * j + 3) ≤ 256 * E (2 * j + 1) ^ 4 * E (2 * j) ^ 6 := by
  have hp := h.positive (2 * j)
  have hq := h.positive (2 * j + 1)
  have ht := (h.level j).1
  have hr := h.positive (2 * j + 2)
  have hd := (h.odd (j + 1)).2
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hd
  calc
    _ ≤ 2 * (8 * t j) * (2 * E (2 * j + 1) * E (2 * j) ^ 3) ^ 3 := by
      apply hd.trans
      have := (h.level (j + 1)).1
      gcongr
      · exact h.level_bound j
      · exact (h.even j).2
    _ = 128 * (t j * E (2 * j) ^ 3) * E (2 * j + 1) ^ 3 * E (2 * j) ^ 6 := by ring
    _ ≤ 128 * (2 * E (2 * j + 1)) * E (2 * j + 1) ^ 3 * E (2 * j) ^ 6 := by
      gcongr 128 * ?_ * _ * _
      linarith [(h.odd j).1]
    _ = _ := by ring

theorem odd_lower (j : ℕ) (hj : j ∉ Set.range m) :
    E (2 * j + 1) ^ 4 * E (2 * j) ^ 6 / 16 ≤ E (2 * j + 3) := by
  have hp := h.positive (2 * j)
  have hq := h.positive (2 * j + 1)
  have ht := (h.level j).1
  have hd := (h.odd (j + 1)).1
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hd
  calc
    _ = (E (2 * j + 1)) * E (2 * j + 1) ^ 3 * E (2 * j) ^ 6 / 16 := by ring
    _ ≤ (2 * t j * E (2 * j) ^ 3) * E (2 * j + 1) ^ 3 * E (2 * j) ^ 6 / 16 := by gcongr; exact (h.odd j).2
    _ = (2 * t j) * (E (2 * j + 1) * E (2 * j) ^ 3 / 2) ^ 3 / 2 := by ring
    _ ≤ _ := by
      apply le_trans _ hd
      have := (h.level (j + 1)).1
      gcongr
      · linarith [(h.low j hj).2]
      · exact (h.even j).1

theorem rates :
    (fun k => E (k + 1)) =o[atTop] E ∧
    (fun k => E (k + 2)) =o[atTop] (fun k => E k ^ 4) := by
  have ht : Tendsto (fun k : ℕ => E (2 * (k / 2))) atTop (𝓝 0) := by
    apply h.zero.comp (f := fun k : ℕ => 2 * (k / 2))
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b + 2)] with k hk
    omega
  have estimates (c : ℝ) (hc : 0 < c) : ∀ᶠ k in atTop,
      E (k + 1) ≤ c * E k ∧ E (k + 2) ≤ c * E k ^ 4 := by
    have hsmall : Tendsto (fun k : ℕ => 256 * E (2 * (k / 2)) ^ 2) atTop (𝓝 0) := by
      simpa using (ht.pow 2).const_mul 256
    filter_upwards [hsmall.eventually_le_const hc] with k hk
    let j := k / 2
    change 256 * E (2 * j) ^ 2 ≤ c at hk
    have hp := h.positive (2 * j)
    have hq := h.positive (2 * j + 1)
    have hu : E (2 * j) ≤ 1 := by linarith [(h.step (2 * j)).1]
    have ha : k = 2 * j ∨ k = 2 * j + 1 := by unfold j; omega
    rcases ha with ha|ha
    · rw [ha]
      constructor
      · linarith [h.next_upper j, mul_le_mul_of_nonneg_right hk hp.le, pow_pos hp 3]
      · linarith [(h.even_bounds j).2, mul_le_mul_of_nonneg_right hk (pow_nonneg hp.le 4),
          pow_pos hp 6]
    · rw [ha]
      have h3 : 2 * E (2 * j) ^ 3 ≤ c := by
        linarith [pow_le_pow_of_le_one hp.le hu (by decide : 2 ≤ 3), sq_nonneg (E (2 * j))]
      have h6 : 256 * E (2 * j) ^ 6 ≤ c := by
        linarith [pow_le_pow_of_le_one hp.le hu (by decide : 2 ≤ 6)]
      exact ⟨by linarith [(h.even j).2, mul_le_mul_of_nonneg_right h3 hq.le],
        by linarith [h.odd_upper j, mul_le_mul_of_nonneg_right h6 (pow_nonneg hq.le 4)]⟩
  constructor <;> rw [isLittleO_iff] <;> intro c hc <;>
    filter_upwards [estimates c hc] with k hk <;>
    simp only [Real.norm_eq_abs, abs_of_pos (h.positive _), abs_of_pos (pow_pos (h.positive _) 4)]
  · exact hk.1
  · exact hk.2

end Pairs
end BFGS.Sextic
