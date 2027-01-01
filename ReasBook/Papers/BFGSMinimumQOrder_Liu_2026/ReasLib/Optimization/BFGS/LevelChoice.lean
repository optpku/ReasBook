/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Topology
noncomputable section
namespace BFGS.Level

/-- Gradient norm after choosing a new level d below p. -/
def nextNorm (G p d : ℝ) := (p - d) / Real.sqrt (1 + p ^ 2) * G

variable {G p : ℝ}

theorem odd_choice (hG : 0 < G) (hp : 0 < p) (k : ℕ) :
    ∃ d, 0 < d ∧ d < p / 2 ∧ d ≤ nextNorm G p d ^ (k + 1) := by
  let c := (p / 2) / Real.sqrt (1 + p ^ 2) * G
  have hc : 0 < c := by unfold c; positivity
  let d := min (p / 4) (c ^ (k + 1))
  have h1 : d ≤ p / 4 := min_le_left _ _
  refine ⟨d, lt_min (by positivity) (by positivity), by linarith, ?_⟩
  apply le_trans (min_le_right _ _)
  apply pow_le_pow_left₀ hc.le
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith : p / 2 ≤ p - d) (Real.sqrt_nonneg _)) hG.le

theorem even_choice (hG : 0 < G) (hp : 0 < p) {ω : ℝ → ℝ}
    (hw : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ d, 0 < d ∧ d < p ∧ ∀ t, 0 < t → t ≤ 2 * nextNorm G p d → ω t ≤ d ^ 2 := by
  have hb := hw.eventually_le_const (show (0 : ℝ) < (p / 2) ^ 2 by positivity)
  obtain ⟨a, ha, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  change 0 < a at ha
  let b := min (p / 2) (a / (4 * G))
  have hb0 : 0 < b := lt_min (by positivity) (by positivity)
  have hb1 : b ≤ p / 2 := min_le_left _ _
  have hb2 : b * (4 * G) ≤ a := (le_div_iff₀ (by positivity : 0 < 4 * G)).mp (min_le_right _ _)
  refine ⟨p - b, by linarith, by linarith, ?_⟩
  intro t ht ht'
  have hs : 1 ≤ Real.sqrt (1 + p ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg p])
  have hratio := div_le_self hb0.le hs
  rw [nextNorm, sub_sub_cancel] at ht'
  have hta : t < a := by nlinarith [mul_le_mul_of_nonneg_right hratio hG.le]
  exact le_trans (hall ⟨ht, hta⟩) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

end BFGS.Level
