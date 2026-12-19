/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_6_1

noncomputable section
open Filter

namespace PowellYuanTrustRegionMethod

/-- Scalar form of Step 3. The provisional reduction is affine in the
incoming penalty, with slope equal to the squared constraint decrease. -/
structure Step3 (p w x y : ℝ) : Prop where
  accept : x / 2 * w ≤ p + x * w → y = x
  reject : ¬ x / 2 * w ≤ p + x * w →
    w ≠ 0 ∧ y = 2 * x + max 0 (-2 * (p + x * w) / w)

namespace Step3

variable {p w x y : ℝ}

theorem same_or_double (h : Step3 p w x y) : y = x ∨ 2 * x ≤ y := by
  by_cases ha : x / 2 * w ≤ p + x * w
  · exact .inl (h.accept ha)
  · exact .inr (by rw [(h.reject ha).2]; exact le_add_of_nonneg_right (le_max_left _ _))

theorem mono (h : Step3 p w x y) (hx : 0 ≤ x) : x ≤ y := by
  rcases h.same_or_double with he|he <;> linarith

theorem corrected (h : Step3 p w x y) (hw : 0 ≤ w) : y / 2 * w ≤ p + y * w := by
  by_cases ha : x / 2 * w ≤ p + x * w
  · rwa [h.accept ha]
  · obtain ⟨hw', hy⟩ := h.reject ha
    have hquot := (div_le_iff₀ (hw.lt_of_ne' hw')).mp (le_max_right 0 (-2 * (p + x * w) / w))
    rw [hy]
    linarith

/-- A uniform threshold for both the penalty and the ratio test. A small
residual gives tangential decrease. A larger one gives a lower bound on the
slope of the predicted reduction as a function of the penalty. -/
theorem thresholds {D C a b ε σ : ℝ}
    (hD : 0 < D) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (hσ : 0 < σ) :
    ∃ α K : ℝ, 0 < α ∧ ∀ {Δ c p w x y : ℝ},
      0 < Δ → Δ ≤ D → 0 ≤ c → σ ≤ x →
      -(C * Δ * c) ≤ p → (c ≤ ε → a * Δ - C * Δ * c ≤ p) →
      c * min c (b * Δ) ≤ w → Step3 p w x y →
        α * Δ ≤ p + y * w ∧ (K ≤ x → y = x) := by
  let δ := min ε (a / (2 * C))
  let β := min (δ / D) b
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hβ : 0 < β := lt_min (by positivity) hb
  let α := min (a / 2) (σ / 2 * δ * β)
  refine ⟨α, 2 * C / β, lt_min (by positivity) (by positivity), ?_⟩
  intro Δ c p w x y hΔ hΔD hc hx hp hp' hw hs
  have hx' := hσ.le.trans hx
  have hy := hx'.trans (hs.mono hx')
  have hw' := (show 0 ≤ c * min c (b * Δ) by positivity).trans hw
  rcases le_total c δ with hsmall|hlarge
  · have hc' := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp
      (hsmall.trans (min_le_right _ _))
    have hlin : a / 2 * Δ ≤ p := by
      linarith only [hp' (hsmall.trans (min_le_left _ _)),
        mul_le_mul_of_nonneg_right hc' hΔ.le]
    have hpos := (mul_pos (half_pos ha) hΔ).le.trans hlin
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ.le).trans
        (hlin.trans (le_add_of_nonneg_right (mul_nonneg hy hw')))
    · intro _
      exact hs.accept (by linarith only [hpos, mul_nonneg hx' hw'])
  · have hlin : β * Δ ≤ min c (b * Δ) := by
      refine le_min ?_ (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le)
      exact (mul_le_mul_of_nonneg_left hΔD hβ.le).trans
        (((le_div_iff₀ hD).mp (min_le_left _ _)).trans hlarge)
    have hden : c * (β * Δ) ≤ w := (mul_le_mul_of_nonneg_left hlin hc).trans hw
    constructor
    · calc
        α * Δ ≤ σ / 2 * δ * β * Δ := mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le
        _ = σ / 2 * (δ * (β * Δ)) := by ring
        _ ≤ y / 2 * w := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · linarith only [hx, hs.mono hx']
          · exact (mul_le_mul_of_nonneg_right hlarge (by positivity)).trans hden
        _ ≤ _ := hs.corrected hw'
    · intro hK
      have hC' := (div_le_iff₀ hβ).mp hK
      apply hs.accept
      linarith only [hp, mul_le_mul_of_nonneg_right hC' (mul_nonneg hc hΔ.le),
        mul_le_mul_of_nonneg_left hden hx']

end Step3

end PowellYuanTrustRegionMethod

end
