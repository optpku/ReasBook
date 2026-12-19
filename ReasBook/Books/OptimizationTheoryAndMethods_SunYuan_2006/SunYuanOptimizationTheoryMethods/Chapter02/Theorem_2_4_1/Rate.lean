/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_1
import ReasLib.Analysis.Convergence.TwoStepProduct
import ReasLib.Analysis.Calculus.LocalExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Sun–Yuan, Theorem 2.4.1, pp. 91–92

The two-step estimate controls the root rate even if the leading coefficient vanishes.
It also shows that a smooth representative of the germ gives exactly the same iteration.
-/

open Filter Topology

private lemma secant_product_estimate {φ : ℝ → ℝ} {z : ℝ}
    (hf : ContDiff ℝ 3 φ) (hz : deriv φ z = 0) (hn : iteratedDeriv 2 φ z ≠ 0) :
    ∃ r > 0, ∃ C : ℝ, ∀ x y, |x - z| < r → |y - z| < r →
      (y ≠ z → interpolationSecantStepDenominator φ x y ≠ 0) →
      |interpolationSecantStep φ x y - z| ≤ C * |x - z| * |y - z| := by
  obtain ⟨r, hr, m, hm, _, _, L, hL, h2, h3, _⟩ :=
    exists_localInterpolationSecantBasin hf hn
  refine ⟨r, hr, L / 2 / m, ?_⟩
  intro x y hx hy hden
  by_cases hy' : y = z
  · subst y
    simp [interpolationSecantStep_eq_self_of_stationary_right hz]
  have hd := hden hy'
  by_cases hx' : x = z
  · subst x
    simp [(interpolationSecantStep_eq_left_iff hd).mpr hz]
  obtain ⟨w, hw, he⟩ := interpolationSecant_absErrorEq_absDslopeQuotient_mul
    hf hz hx' hy' hd (iteratedDerivTwo_ne_zero_on_uIoo_of_abs_sub_lt hm h2 hx hy)
  obtain ⟨v, hv, hv'⟩ := slope_dslope_eq_half_iteratedDerivThree_of_abs_sub_lt
    hf hx hy hx' hy' (ne_of_interpolationSecantStepDenominator_ne_zero hd)
  have hlow := (h2 w (abs_sub_lt_of_mem_uIoo_of_abs_sub_lt hx hy hw)).1
  have hupp := h3 v (hv.trans_lt (max_lt hx hy))
  rw [he, hv', abs_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    mul_right_comm _ |y - z|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact div_le_div₀ (by positivity) (by gcongr) hm hlow

/-- Inside any prescribed neighborhood, the germ determines the whole valid run. -/
theorem interpolationSecant_local_rootRate {φ ψ : ℝ → ℝ} {z : ℝ}
    (hf : ContDiff ℝ 3 ψ) (heq : ψ =ᶠ[𝓝 z] φ)
    (hz : deriv φ z = 0) (hn : iteratedDeriv 2 φ z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ, let α := interpolationSecantSequence φ a b
      |a - z| < δ → |b - z| < δ → IsValidInterpolationSecantRun φ z α →
      (∀ n, |α n - z| < ε) ∧ α = interpolationSecantSequence ψ a b ∧
        IsValidInterpolationSecantRun ψ z α ∧ Tendsto α atTop (𝓝 z) ∧
        rRate (.ofGtOne Real.goldenRatio Real.one_lt_goldenRatio) α z < 1 := by
  obtain ⟨r, hr, C, hC⟩ := secant_product_estimate hf (heq.deriv.eq_of_nhds.trans hz)
    (by rwa [(heq.iteratedDeriv 2).eq_of_nhds])
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff.mp heq.deriv
  let t := min ε (min r s)
  have ht : 0 < t := lt_min hε (lt_min hr hs)
  obtain ⟨δ, hδ, hrec⟩ := exists_radius_rRate_goldenRatio_of_twoStepProduct z ht C
  refine ⟨δ, hδ, ?_⟩
  intro a b α ha hb hv
  have same {x : ℝ} (hx : ‖x - z‖ < t) : deriv ψ x = deriv φ x :=
    he (by rw [dist_eq_norm]; exact ((lt_min_iff.mp (lt_min_iff.mp hx).2).2))
  have small {x : ℝ} (hx : ‖x - z‖ < t) : |x - z| < r := by
    rw [Real.norm_eq_abs] at hx
    exact (lt_min_iff.mp (lt_min_iff.mp hx).2).1
  have hs' (k : ℕ) (hx : ‖α k - z‖ < t) (hy : ‖α (k+1) - z‖ < t) :
      α (k+2) = interpolationSecantStep ψ (α k) (α (k+1)) := by
    change interpolationSecantStep φ (α k) (α (k+1)) = _
    simp only [interpolationSecantStep, interpolationSecantStepDenominator, same hx, same hy]
  have valid (k : ℕ) (hx : ‖α k - z‖ < t) (hy : ‖α (k+1) - z‖ < t)
      (hne : α (k+1) ≠ z) : interpolationSecantStepDenominator ψ (α k) (α (k+1)) ≠ 0 := by
    simp only [interpolationSecantStepDenominator, same hx, same hy]
    exact hv k hne
  obtain ⟨hstay, hlim⟩ := hrec α (by simpa [α] using ha) (by simpa [α] using hb)
    (fun k hx hy => by
      rw [hs' k hx hy]
      simpa only [Real.norm_eq_abs] using hC _ _ (small hx) (small hy) (valid k hx hy))
  exact ⟨fun n => by simpa only [Real.norm_eq_abs] using (lt_min_iff.mp (hstay n)).1,
    eq_interpolationSecantSequence_of_step_eq (fun k => hs' k (hstay _) (hstay _)),
    fun k => valid k (hstay _) (hstay _), hlim⟩

/-- Theorem 2.4.1 in the root-rate sense, with local smoothness only. -/
theorem interpolationSecant_hasRRate_goldenRatio
    (φ : ℝ → ℝ) (z : ℝ) (hf : ContDiffAt ℝ 3 φ z)
    (hz : deriv φ z = 0) (hn : iteratedDeriv 2 φ z ≠ 0) :
    ∃ δ > 0, ∀ a b : ℝ, let α := interpolationSecantSequence φ a b
      |a - z| < δ → |b - z| < δ → IsValidInterpolationSecantRun φ z α →
      Tendsto α atTop (𝓝 z) ∧
        rRate (.ofGtOne Real.goldenRatio Real.one_lt_goldenRatio) α z < 1 := by
  obtain ⟨ψ, hψ, heq⟩ := ContDiffAt.exists_contDiff_eventuallyEq (n := 3) hf
  obtain ⟨δ, hδ, h⟩ := interpolationSecant_local_rootRate hψ heq hz hn zero_lt_one
  exact ⟨δ, hδ, fun a b ha hb hv => (h a b ha hb hv).2.2.2⟩

/-- If the cubic coefficient is nonzero, even the positive quotient limit
holds under the local hypotheses and ordinary nonzero denominators. -/
theorem interpolationSecant_local_hasQOrder_goldenRatio
    (φ : ℝ → ℝ) (z : ℝ) (hf : ContDiffAt ℝ 3 φ z)
    (hz : deriv φ z = 0) (hn : iteratedDeriv 2 φ z ≠ 0)
    (hc : iteratedDeriv 3 φ z ≠ 0) :
    ∃ δ > 0, ∀ a b : ℝ, let α := interpolationSecantSequence φ a b
      |a - z| < δ → |b - z| < δ →
      (∀ k, interpolationSecantStepDenominator φ (α k) (α (k + 1)) ≠ 0) →
      ∃ β, HasQOrderConvergenceTo α z Real.goldenRatio β := by
  obtain ⟨ψ, hψ, heq⟩ := ContDiffAt.exists_contDiff_eventuallyEq (n := 3) hf
  obtain ⟨δ, hδ, h⟩ := interpolationSecant_local_rootRate hψ heq hz hn zero_lt_one
  obtain ⟨s, hs, hq⟩ := interpolationSecant_hasQOrderConvergenceTo_goldenRatio ψ z hψ
    (heq.deriv.eq_of_nhds.trans hz) (by rwa [(heq.iteratedDeriv 2).eq_of_nhds])
    (by rwa [(heq.iteratedDeriv 3).eq_of_nhds])
  refine ⟨min δ s, lt_min hδ hs, ?_⟩
  intro a b α ha hb hden
  have nfix (k : ℕ) : α (k + 1) ≠ z := by
    intro hhit
    have ht := interpolationSecantSequence_eq_stationary_of_hit
      (a₀ := a) (a₁ := b) (k := k) hz hhit
    exact ne_of_interpolationSecantStepDenominator_ne_zero (hden (k+1))
      (hhit.trans (ht _ (by omega)).symm)
  have na : a ≠ z := by
    intro ha'
    apply nfix 1
    exact ((interpolationSecantStep_eq_left_iff (hden 0)).mpr
      (show deriv φ a = 0 by rwa [ha'])).trans ha'
  obtain ⟨_, he, hv, _⟩ := h a b (lt_min_iff.mp ha).1 (lt_min_iff.mp hb).1
    (fun k _ => hden k)
  unfold α
  rw [he] at hv ⊢
  exact hq a b (lt_min_iff.mp ha).2 (lt_min_iff.mp hb).2 na (nfix 0) hv
