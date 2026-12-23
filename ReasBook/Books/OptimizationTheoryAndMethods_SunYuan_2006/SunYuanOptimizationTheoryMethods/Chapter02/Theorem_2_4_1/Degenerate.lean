/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_1

/-!
# Sharpness of the hypotheses in Sun–Yuan 2.4.1

For a quadratic plus a quartic, strictly decreasing positive initial data give
an infinite, well-defined run. A positive quotient limit at the golden ratio is
incompatible with the vanishing leading coefficient of its two-step recurrence.
-/

open Filter Topology

noncomputable section

namespace SecantQuartic

def objective (x : ℝ) := x ^ 2 / 2 + x ^ 4 / 4

theorem gradient : deriv objective = fun x => x + x ^ 3 := by
  funext x
  have h := (((hasDerivAt_id' x).pow 2).div_const 2).add
    (((hasDerivAt_id' x).pow 4).div_const 4)
  exact h.deriv.trans (by norm_num)

theorem curvature : iteratedDeriv 2 objective 0 = 1 := by
  rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, gradient]
  have h := (hasDerivAt_id' (0 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).pow 3)
  exact h.deriv.trans (by norm_num)

def factor (x y : ℝ) := (x + y) / (1 + x ^ 2 + x * y + y ^ 2)

private theorem step {x y : ℝ} (hy : 0 < y) (hlt : y < x) :
    interpolationSecantStepDenominator objective x y ≠ 0 ∧
    interpolationSecantStep objective x y = factor x y * y * x ∧
    0 < interpolationSecantStep objective x y ∧
    interpolationSecantStep objective x y < y := by
  have hx := hy.trans hlt
  have hD : 0 < 1 + x ^ 2 + x * y + y ^ 2 := by positivity
  have h : interpolationSecantStepDenominator objective x y =
      (y-x) * (1 + x ^ 2 + x * y + y ^ 2) := by
    rw [interpolationSecantStepDenominator, gradient]
    ring
  have hne := sub_ne_zero.mpr hlt.ne
  have he : interpolationSecantStep objective x y = factor x y * y * x := by
    rw [interpolationSecantStep, h, gradient, factor]
    field_simp
    ring
  refine ⟨by rw [h]; exact mul_ne_zero hne hD.ne', he, ?_, ?_⟩
  · rw [he, factor]
    positivity
  · rw [he, factor]
    field_simp
    nlinarith [sq_nonneg y]

/-- Every neighborhood contains initial data for which the stronger quotient
interpretation of the textbook assertion fails, even without finite termination. -/
theorem failure_of_positive_golden_quotient (δ : ℝ) (hδ : 0 < δ) :
    ∃ a b : ℝ, let x := interpolationSecantSequence objective a b
      |a - 0| < δ ∧ |b - 0| < δ ∧
      (∀ k, interpolationSecantStepDenominator objective (x k) (x (k+1)) ≠ 0) ∧
      ¬ ∃ β, HasQOrderConvergenceTo x 0 Real.goldenRatio β := by
  let a := δ / 2
  let b := δ / 4
  let x := interpolationSecantSequence objective a b
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have dec (k : ℕ) : 0 < x (k+1) ∧ x (k+1) < x k := by
    induction k with
    | zero => exact ⟨hb, show b < a by unfold a b; linarith⟩
    | succ n ih => exact (step ih.1 ih.2).2.2
  have pos (k : ℕ) := (dec k).1.trans (dec k).2
  refine ⟨a, b, ?_, ?_, fun k => (step (dec k).1 (dec k).2).1, ?_⟩
  · rw [sub_zero, abs_of_pos ha]; unfold a; linarith
  · rw [sub_zero, abs_of_pos hb]; unfold b; linarith
  rintro ⟨β, hq⟩
  let R := fun k : ℕ => x (k+1) / (x k ^ Real.goldenRatio)
  have hR : Tendsto R atTop (𝓝 β) := by
    apply (show Tendsto (qErrorRatio x 0 Real.goldenRatio) atTop (𝓝 β) from
      hq.ratio_tendsto).congr'
    filter_upwards with k
    simp only [qErrorRatio, R, sub_zero, Real.norm_eq_abs, abs_of_pos (pos _)]
    rfl
  have ht : Tendsto x atTop (𝓝 0) := hq.tendsto
  have ht' : Tendsto (fun k => x (k+1)) atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun k => factor (x k) (x (k+1))) atTop (𝓝 0) := by
    unfold factor
    have h := (ht.add ht').div
      (((tendsto_const_nhds (x := (1 : ℝ)) |>.add (ht.pow 2)).add (ht.mul ht')).add
        (ht'.pow 2)) (by norm_num)
    simpa using! h
  have hn := Real.rpow_pos_of_pos hq.beta_pos (Real.goldenRatio - 1)
  have h₀ : Tendsto (fun k => R (k+1)) atTop (𝓝 0) := by
    have h := hc.div (hR.rpow_const (p := Real.goldenRatio - 1)
      (Or.inl hq.beta_pos.ne')) hn.ne'
    rw [zero_div] at h
    apply h.congr'
    filter_upwards with k
    exact (goldenQRatio_recurrence (e := x) (c := fun n => factor (x n) (x (n+1)))
      (pos k) (pos (k+1)) (step (dec k).1 (dec k).2).2.1).symm
  exact hq.beta_pos.ne (tendsto_nhds_unique h₀ (hR.comp (tendsto_add_atTop_nat 1)))

theorem counterexample :
    ContDiff ℝ 3 objective ∧ deriv objective 0 = 0 ∧ iteratedDeriv 2 objective 0 ≠ 0 ∧
    ¬ ∃ δ > 0, ∀ a b : ℝ, let x := interpolationSecantSequence objective a b
      |a - 0| < δ → |b - 0| < δ →
      (∀ k, interpolationSecantStepDenominator objective (x k) (x (k+1)) ≠ 0) →
      ∃ β, HasQOrderConvergenceTo x 0 Real.goldenRatio β := by
  refine ⟨by unfold objective; fun_prop, by simp [gradient], by simp [curvature], ?_⟩
  rintro ⟨δ, hδ, h⟩
  obtain ⟨a, b, ha, hb, hd, hn⟩ := failure_of_positive_golden_quotient δ hδ
  exact hn (h a b ha hb hd)

end SecantQuartic
