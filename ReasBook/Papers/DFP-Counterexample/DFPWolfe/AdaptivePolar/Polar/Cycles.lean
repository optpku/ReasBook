/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Polar.Step
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import all DFPWolfe.Support.FixedPolar.SingleStepLimit
import all ReasLib.Optimization.DFP.Polar.General.Normalized
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2

/-!
# Lemma 4. The reference cycle and adaptive scaling
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General
open DFPWolfe.Support.FixedPolar.SingleStepLimit

/-- Helper for lem:fixed-continuation. The common first entry and the two
reference slopes' parameters from eq:fixed-family. -/
structure Reference where
  /-- The common normalized first entry in lem:fixed-continuation. -/
  γ : ℝ
  /-- The even coefficient in lem:fixed-continuation. -/
  e : ℝ
  /-- The odd coefficient in lem:fixed-continuation. -/
  o : ℝ
  /-- Positivity of the common diagonal in lem:fixed-continuation. -/
  gamma_pos : 0 < γ
  /-- Positivity of the smaller coefficient in lem:fixed-continuation. -/
  odd_pos : 0 < o
  /-- Strict ordering of the coefficients in lem:fixed-continuation. -/
  lt : o < e
  /-- The returning turn in lem:fixed-continuation is positive. -/
  return_pos : 0 < o + 1 / (γ * o) - e

namespace Reference

variable (p : Reference)

/-- Helper for lem:fixed-continuation. The two free entries of the even reference. -/
def center : ℝ × ℝ := (p.γ * p.e, 1 + p.γ * p.e ^ 2)

/-- Helper for lem:fixed-continuation. First turn divided by the scale,
chosen to cancel variation of the incoming slope. -/
def firstTurn (x : ℝ × ℝ) : ℝ := Normalized.slope (p.γ, x) - p.o

/-- Helper for lem:fixed-continuation. The second turn divided by the scale. -/
def secondTurn : ℝ := p.o + 1 / (p.γ * p.o) - p.e

/-- Helper for lem:fixed-continuation. The odd output at the incoming scale.
The two parameters are the scale and the exponent of the gradient correction. -/
def oddOutput (x u : ℝ × ℝ) : State :=
  Normalized.stage (p.firstTurn x) u.1 (p.γ, x) 1 (Real.exp (-u.2))

/-- Helper for lem:fixed-continuation. The even output before renormalization. -/
def output (x u : ℝ × ℝ) : State :=
  Normalized.stage p.secondTurn u.1 (p.oddOutput x u) (Real.exp (-u.2)) 1

/-- Helper for lem:fixed-continuation. The coefficient in square brackets
in eq:positive-drift, at a variable incoming state. -/
def drift (x : ℝ × ℝ) : ℝ :=
  1 / (p.o * p.secondTurn) -
    (p.γ * Normalized.slope (p.γ, x) - x.1) / p.firstTurn x

/-- Helper for lem:fixed-continuation. The even reference has the stated slope. -/
theorem evenSlope :
    Normalized.slope (p.γ, p.center) = p.e + 1 / (p.γ * p.e) := by
  have h := slope_cycleState p.gamma_pos.ne' (p.odd_pos.trans p.lt).ne'
  rw [cycleState_apply] at h
  rw [Estimates.slope_eq_original, center]
  exact h

/-- Helper for lem:fixed-continuation. The even reference turn is strictly positive. -/
theorem firstTurn_pos : 0 < p.firstTurn p.center := by
  rw [firstTurn, p.evenSlope]
  have h := one_div_pos.mpr (mul_pos p.gamma_pos (p.odd_pos.trans p.lt))
  exact sub_pos.mpr (p.lt.trans (lt_add_of_pos_right _ h))

/-- Helper for lem:fixed-continuation. The adaptive first turn resets the
limiting odd state exactly for every incoming pair of free entries. -/
theorem firstReset (x : ℝ × ℝ) :
    Normalized.leadingStage (p.firstTurn x) (p.γ, x) = cycleState p.γ p.o := by
  simp only [Normalized.leadingStage_apply, firstTurn, Normalized.slope_def,
    sub_sub_cancel, cycleState_apply]

/-- Helper for lem:fixed-continuation. The odd output at zero perturbation
is independent of the incoming free entries. -/
theorem oddOutput_zero (x : ℝ × ℝ) :
    p.oddOutput x 0 = cycleState p.γ p.o := by
  simp only [oddOutput, Prod.fst_zero, Prod.snd_zero, neg_zero, Real.exp_zero,
    Normalized.stage_zero, firstReset]

/-- Helper for lem:fixed-continuation. The limiting full cycle sends the
entire slice with diagonal `γ` to the even reference. -/
theorem output_zero (x : ℝ × ℝ) : p.output x 0 = (p.γ, p.center) := by
  simp only [output, Prod.fst_zero, Prod.snd_zero, neg_zero, Real.exp_zero,
    oddOutput_zero, Normalized.stage_zero]
  rw [Normalized.leadingStage_apply, ← Normalized.slope_def, Estimates.slope_eq_original,
    slope_cycleState p.gamma_pos.ne' p.odd_pos.ne', secondTurn, sub_sub_cancel,
    center, cycleState_apply]

/-- Helper for lem:fixed-continuation. At the reference the drift is the
difference of the inverse coefficient-turn products. -/
theorem drift_center :
    p.drift p.center = 1 / (p.o * p.secondTurn) - 1 / (p.e * p.firstTurn p.center) := by
  have he := p.odd_pos.trans p.lt
  have h : p.γ * Normalized.slope (p.γ, p.center) - p.center.1 = 1 / p.e := by
    rw [p.evenSlope, center]
    dsimp only
    field_simp [p.gamma_pos.ne', he.ne']
    ring
  rw [drift, h]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Helper for eq:positive-drift. The common diagonal cancels from the
numerator of the difference of the two reciprocal products. -/
theorem drift_formula :
    p.drift p.center = (p.e ^ 2 - p.o ^ 2) /
      (p.e * p.o * p.firstTurn p.center * p.secondTurn) := by
  have he := p.odd_pos.trans p.lt
  have hdiff : p.e * p.firstTurn p.center - p.o * p.secondTurn = p.e ^ 2 - p.o ^ 2 := by
    rw [firstTurn, p.evenSlope, secondTurn]
    field_simp [p.gamma_pos.ne', p.odd_pos.ne', he.ne']
    ring
  have ho : 0 < p.secondTurn := p.return_pos
  rw [p.drift_center, ← hdiff]
  field_simp [p.odd_pos.ne', he.ne', p.firstTurn_pos.ne', ho.ne']

/-- Helper for lem:fixed-continuation. Strict ordering of the two
coefficients makes the diagonal drift positive. -/
theorem drift_pos : 0 < p.drift p.center := by
  rw [p.drift_formula]
  exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ p.lt p.odd_pos.le (NeZero.ne 2)))
    (mul_pos (mul_pos (mul_pos (p.odd_pos.trans p.lt) p.odd_pos) p.firstTurn_pos) p.return_pos)

/-- Helper for lem:fixed-continuation. The first output is jointly analytic
in the free entries and the two independent small parameters. -/
theorem oddOutput_analytic {x : ℝ × ℝ} (hx : 0 < x.1) (ha : 0 < p.firstTurn x) :
    AnalyticAt ℝ (Function.uncurry p.oddOutput) (x, 0) := by
  have hσ : Normalized.stageSigma (p.firstTurn x) 0 (p.γ, x) 1 (Real.exp (-0)) ≠ 0 := by
    simp [stageSigma_zero]
  unfold Function.uncurry oddOutput
  refine Normalized.stageAlong_analyticAt ?_ ?_ ?_ analyticAt_const ?_ ?_ rfl ?_ hσ
  · simp only [firstTurn, Normalized.slope_def]
    have h₁ : AnalyticAt ℝ (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.1) (x, 0) :=
      analyticAt_fst.comp analyticAt_fst
    have h₂ : AnalyticAt ℝ (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.2) (x, 0) :=
      analyticAt_snd.comp analyticAt_fst
    exact (h₂.div h₁ hx.ne').sub analyticAt_const
  · exact analyticAt_fst.comp analyticAt_snd
  · exact analyticAt_const.prod analyticAt_fst
  · exact (analyticAt_snd.comp analyticAt_snd).neg.rexp'
  · exact ha.ne'
  · exact hx.ne'

/-- Helper for lem:fixed-continuation. Both raw outputs are analytic on the
regular even slice at zero scale and zero amplitude. -/
theorem output_analytic {x : ℝ × ℝ} (hx : 0 < x.1) (ha : 0 < p.firstTurn x) :
    AnalyticAt ℝ (Function.uncurry p.output) (x, 0) := by
  have hσ : Normalized.stageSigma p.secondTurn 0 (p.oddOutput x 0) (Real.exp (-0)) 1 ≠ 0 := by
    simp [stageSigma_zero]
  have hc : (p.oddOutput x 0).2.1 ≠ 0 := by
    rw [oddOutput_zero, cycleState_apply]
    exact (mul_pos p.gamma_pos p.odd_pos).ne'
  unfold Function.uncurry output
  refine Normalized.stageAlong_analyticAt analyticAt_const ?_ ?_ ?_ analyticAt_const ?_ rfl ?_ hσ
  · exact analyticAt_fst.comp analyticAt_snd
  · exact p.oddOutput_analytic hx ha
  · exact (analyticAt_snd.comp analyticAt_snd).neg.rexp'
  · exact p.return_pos.ne'
  · exact hc

/-- Helper for lem:fixed-continuation. The first diagonal differential of
the common-scale output is twice the drift in eq:positive-drift. -/
theorem output_deriv {x : ℝ × ℝ} (hx : 0 < x.1) (ha : 0 < p.firstTurn x) :
    HasDerivAt (fun t : ℝ ↦ (p.output x (0, t)).1) (2 * p.drift x) 0 := by
  have hc : (Normalized.leadingStage (p.firstTurn x) (p.γ, x)).2.1 ≠ 0 := by
    rw [firstReset, cycleState_apply]
    exact (mul_pos p.gamma_pos p.odd_pos).ne'
  have h := Estimates.hasDerivAt_twoStep_zeroScale_first
    (fun _ ↦ p.firstTurn x) (fun _ ↦ p.secondTurn) (fun _ ↦ 1)
    (p.γ, x) analyticAt_const analyticAt_const ha.ne' p.return_pos.ne' hx.ne' hc
  have ho : ((cycleState p.γ p.o).1 * Normalized.slope (cycleState p.γ p.o) -
      (cycleState p.γ p.o).2.1) / p.secondTurn = 1 / (p.o * p.secondTurn) := by
    rw [Estimates.slope_eq_original, slope_cycleState p.gamma_pos.ne' p.odd_pos.ne',
      cycleState_apply]
    dsimp only
    have hpos : 0 < p.secondTurn := p.return_pos
    field_simp [p.gamma_pos.ne', p.odd_pos.ne', hpos.ne']
    ring
  rw [p.firstReset, ho, mul_one] at h
  simpa only [Normalized.twoStep_apply, Normalized.cycleStage_even, Normalized.cycleStage_odd,
    Normalized.feedback_def, neg_mul, one_mul, output, oddOutput, drift] using h

/-- Helper for lem:fixed-continuation. The leading drift stays positive
on a closed neighborhood of the even reference. -/
private theorem regularNeighborhood :
    ∃ r > 0, ∀ x ∈ Metric.closedBall p.center r,
      0 < x.1 ∧ 0 < p.firstTurn x ∧ p.drift p.center / 2 < p.drift x := by
  have hc : 0 < p.center.1 := mul_pos p.gamma_pos (p.odd_pos.trans p.lt)
  have ha : ContinuousAt p.firstTurn p.center := by
    unfold firstTurn
    simp only [Normalized.slope_def]
    fun_prop (disch := exact hc.ne')
  have hd : ContinuousAt p.drift p.center := by
    unfold drift
    simp only [Normalized.slope_def]
    fun_prop (disch := first | exact hc.ne' | exact p.firstTurn_pos.ne')
  have he : ∀ᶠ x in 𝓝 p.center, 0 < x.1 ∧ 0 < p.firstTurn x ∧
      p.drift p.center / 2 < p.drift x :=
    (continuousAt_fst.tendsto.eventually (eventually_gt_nhds hc)).and
      ((ha.tendsto.eventually (eventually_gt_nhds p.firstTurn_pos)).and
        (hd.tendsto.eventually (eventually_gt_nhds (half_lt_self p.drift_pos))))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨r / 2, half_pos hr, fun _ hx ↦ h ((Metric.mem_closedBall.mp hx).trans_lt
    (half_lt_self hr))⟩

/-- Helper for lem:fixed-continuation. The two outputs stay uniformly close
to their reference states. The common-scale diagonal has the signed expansion
of eq:positive-drift throughout the even neighborhood. -/
theorem uniformCycle :
    ∃ r > 0, ∃ C > 0, ∃ ε > 0, ∀ x ∈ Metric.closedBall p.center r,
      ∀ τ t : ℝ, ‖(τ, t)‖ < ε →
      p.drift p.center / 2 < p.drift x ∧
      ‖p.oddOutput x (τ, t) - cycleState p.γ p.o‖ ≤ C * (|t| + τ ^ 2) ∧
      ‖p.output x (τ, t) - (p.γ, p.center)‖ ≤ C * (|t| + τ ^ 2) ∧
      |(p.output x (τ, t)).1 - p.γ - t * (2 * p.drift x)| ≤ C * (τ ^ 2 + t ^ 2) := by
  obtain ⟨r, hr, hreg⟩ := p.regularNeighborhood
  have hk := isCompact_closedBall p.center r
  have hy (x) (hx : x ∈ Metric.closedBall p.center r) :=
    p.oddOutput_analytic (hreg x hx).1 (hreg x hx).2.1
  have heven (x) (hx : x ∈ Metric.closedBall p.center r) :
      fderiv ℝ (p.oddOutput x) 0 (1, 0) = 0 := by
    have hdiff : DifferentiableAt ℝ (p.oddOutput x) 0 :=
      ((hy x hx).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    exact Estimates.fderiv_scale_eq_zero_of_even hdiff
      (fun τ ↦ Normalized.stage_neg _ τ _ _ _)
  obtain ⟨B, _, δ, hδ, hodd⟩ := Estimates.uniformParameterPerturbation hk
    (fun x hx ↦ (hy x hx).contDiffAt) heven
  have hsym (x : ℝ × ℝ) (τ : ℝ) : p.output x (-τ, 0) = p.output x (τ, 0) := by
    simp only [output, oddOutput, Normalized.stage_neg]
  obtain ⟨C, hC, ε, hε, hw⟩ := compactTaylor hk p.output (fun x ↦ 2 * p.drift x)
    (fun x hx ↦ p.output_analytic (hreg x hx).1 (hreg x hx).2.1)
    (fun x _ ↦ hsym x)
    (fun x hx ↦ p.output_deriv (hreg x hx).1 (hreg x hx).2.1)
  refine ⟨r, hr, max C B, lt_max_of_lt_left hC, min ε δ, lt_min hε hδ, ?_⟩
  intro x hx τ t h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  have hY := hodd x hx τ t h₂
  have hW := hw x hx τ t h₁
  rw [oddOutput_zero] at hY
  rw [output_zero] at hW
  have hn := add_nonneg (abs_nonneg t) (sq_nonneg τ)
  exact ⟨(hreg x hx).2.2, hY.trans (mul_le_mul_of_nonneg_right (le_max_right C B) hn),
    hW.1.trans (mul_le_mul_of_nonneg_right (le_max_left C B) hn),
    hW.2.trans (mul_le_mul_of_nonneg_right (le_max_left C B)
      (add_nonneg (sq_nonneg τ) (sq_nonneg t)))⟩

/-- Helper for lem:fixed-continuation. Since `β < 1`, the square of the
scale is negligible compared with the gradient perturbation. -/
theorem smallQuadratic {β D : ℝ} (hβ : β < 1) (hD : 0 < D) (C : ℝ) :
    ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → C * τ ^ 2 ≤ D * τ ^ (1 + β) := by
  have he : 0 < 1 - β := sub_pos.mpr hβ
  have hc : ContinuousAt (fun τ : ℝ ↦ C * τ ^ (1 - β)) 0 := by
    fun_prop (disch := positivity)
  have hzero : C * (0 : ℝ) ^ (1 - β) < D := by
    rwa [Real.zero_rpow he.ne', mul_zero]
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp
    (hc.tendsto.eventually (eventually_lt_nhds hzero))
  refine ⟨ε, hε, ?_⟩
  intro τ hτ ht
  have hd : dist τ 0 < ε := by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hτ]
  have hpow : τ ^ 2 = τ ^ (1 - β) * τ ^ (1 + β) := by
    have hexp : (1 - β) + (1 + β) = 2 := by ring
    rw [← Real.rpow_add hτ, hexp, Real.rpow_two]
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h hd).le (Real.rpow_nonneg hτ.le _)

/-- Helper for lem:fixed-continuation. The two errors are of order
`τ^(1+β)` and the gain in the leading diagonal is bounded below by a
strictly positive multiple of this same quantity. -/
theorem cycleGrowth {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ r > 0, ∃ C > 0, ∃ ε > 0, ∀ x ∈ Metric.closedBall p.center r,
      ∀ τ : ℝ, 0 < τ → τ < ε →
      let t := τ ^ (1 + β)
      ‖p.oddOutput x (τ, t) - cycleState p.γ p.o‖ ≤ C * t ∧
      ‖p.output x (τ, t) - (p.γ, p.center)‖ ≤ C * t ∧
      p.drift p.center / 2 * t ≤ (p.output x (τ, t)).1 - p.γ := by
  obtain ⟨r, hr, C, hC, ε, hε, h⟩ := p.uniformCycle
  obtain ⟨δ, hδ, hq⟩ := smallQuadratic hβ' (half_pos p.drift_pos) (2 * C)
  refine ⟨r, hr, 2 * C, mul_pos zero_lt_two hC, min ε (min 1 δ),
    lt_min hε (lt_min zero_lt_one hδ), ?_⟩
  intro x hx τ hτ hsmall t
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨hτ₁, hτδ⟩ := lt_min_iff.mp h₂
  have ht : 0 < t := Real.rpow_pos_of_pos hτ _
  obtain ⟨hsq, hle⟩ := amplitudeBounds hτ hτ₁.le hβ hβ'
  have hn : ‖(τ, t)‖ < ε := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hτ]
    exact max_lt h₁ (hle.trans_lt h₁)
  obtain ⟨hd, hy, hw, hdif⟩ := h x hx τ t hn
  have hb : C * (|t| + τ ^ 2) ≤ 2 * C * t := by
    rw [abs_of_pos ht, mul_assoc, two_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hC.le
  refine ⟨hy.trans hb, hw.trans hb, ?_⟩
  have hrem : C * (τ ^ 2 + t ^ 2) ≤ p.drift p.center / 2 * t := by
    apply le_trans _ (hq τ hτ hτδ)
    rw [mul_assoc, two_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ ht.le hle 2)) hC.le
  have hlow := (abs_le.mp (hdif.trans hrem)).1
  linarith only [hlow, mul_lt_mul_of_pos_right hd ht]

/-- Helper for lem:fixed-continuation. This dilation is the quotient
`τⱼ / τⱼ₊₁` for the common-scale even output `w`. -/
def dilation (w : State) : ℝ := Real.sqrt (w.1 / p.γ)

/-- Helper for lem:fixed-continuation. The two free entries after restoring
the first diagonal entry to `γ` by a diagonal congruence. -/
def rescaled (w : State) : ℝ × ℝ := (w.2.1 / p.dilation w, w.2.2)

/-- Helper for lem:fixed-continuation. Dividing the scale by the dilation
sets the first entry to exactly the prescribed value. -/
theorem dilation_sq {w : State} (hw : 0 < w.1) :
    p.dilation w ^ 2 = w.1 / p.γ := Real.sq_sqrt (div_pos hw p.gamma_pos).le

/-- Helper for lem:fixed-continuation. Positive small diagonal gain gives
a scale decrease with two-sided quantitative bounds. -/
theorem dilationBounds {w : State} (h : p.γ < w.1) (h' : w.1 - p.γ ≤ p.γ) :
    1 < p.dilation w ∧ p.dilation w ≤ 2 ∧
      (w.1 - p.γ) / (3 * p.γ) ≤ p.dilation w - 1 ∧
      p.dilation w - 1 ≤ (w.1 - p.γ) / p.γ := by
  have hg := p.gamma_pos
  have he : p.dilation w ^ 2 * p.γ = w.1 :=
    (eq_div_iff hg.ne').mp (p.dilation_sq (hg.trans h))
  have hlow : 1 < p.dilation w := by
    have hr : 1 < w.1 / p.γ := by rwa [lt_div_iff₀ hg, one_mul]
    have hnn : 0 ≤ p.dilation w := Real.sqrt_nonneg _
    nlinarith [p.dilation_sq (hg.trans h)]
  have hu : p.dilation w ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨zero_le_two, (div_le_iff₀ hg).mpr ?_⟩
    linarith
  have h3 : 0 < 3 * p.γ := by positivity
  refine ⟨hlow, hu, (div_le_iff₀ h3).mpr ?_,
    (le_div_iff₀ hg).mpr ?_⟩
  · have hprod := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlow.le)
      (sub_nonneg.mpr hu)) hg.le
    linarith only [he, hprod]
  · have hprod := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlow.le)
      (zero_lt_one.trans hlow).le) hg.le
    linarith only [he, hprod]

/-- Helper for lem:fixed-continuation. The next free state is within a
fixed multiple of the unscaled matrix error of the current cycle. -/
theorem rescaledBound {w : State} {b : ℝ}
    (hw : ‖w - (p.γ, p.center)‖ ≤ b) (h : p.γ < w.1) (hb : b ≤ p.γ) :
    ‖p.rescaled w - p.center‖ ≤ (1 + |p.center.1| / p.γ) * b := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff] at hw
  have hle : w.1 - p.γ ≤ b := (le_abs_self _).trans hw.1
  obtain ⟨hl, _, _, hhigh⟩ := p.dilationBounds h (hle.trans hb)
  have hg := p.gamma_pos
  have hpos := zero_lt_one.trans hl
  have hb₀ := le_trans (abs_nonneg _) hw.1
  have hbig : b ≤ (1 + |p.center.1| / p.γ) * b := by
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (abs_nonneg _) hg.le) hb₀)
  simp only [rescaled, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff]
  refine ⟨?_, hw.2.2.trans hbig⟩
  have heq : w.2.1 / p.dilation w - p.center.1 =
      ((w.2.1 - p.center.1) - p.center.1 * (p.dilation w - 1)) / p.dilation w := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hpos]
  apply le_trans (div_le_self (abs_nonneg _) hl.le)
  apply le_trans (abs_sub _ _)
  rw [abs_mul, abs_of_pos (sub_pos.mpr hl)]
  have hu := hhigh.trans (div_le_div_of_nonneg_right hle hg.le)
  apply le_trans (add_le_add hw.2.1 (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))
  apply le_of_eq
  ring

/-- Helper for lem:fixed-continuation. Each inverse-amplitude increment
is bounded by constant multiples of the relative diagonal gain divided by `t`. -/
theorem inverseAmplitudeBounds {w : State} {τ β : ℝ} (hτ : 0 < τ)
    (hβ : 0 < β) (hβ' : β < 1) (h : p.γ < w.1) (h' : w.1 - p.γ ≤ p.γ) :
    let t := τ ^ (1 + β)
    let t' := (τ / p.dilation w) ^ (1 + β)
    t ≤ 4 * t' ∧
      (w.1 - p.γ) / (3 * p.γ) / t ≤ t'⁻¹ - t⁻¹ ∧
      t'⁻¹ - t⁻¹ ≤ (w.1 - p.γ) / p.γ / t := by
  intro t t'
  obtain ⟨hl, hu, hlow, _⟩ := p.dilationBounds h h'
  have hg := p.gamma_pos
  have hp := zero_lt_one.trans hl
  have ht : 0 < t := Real.rpow_pos_of_pos hτ _
  have ht' : 0 < t' := Real.rpow_pos_of_pos (div_pos hτ hp) _
  have h₁ : p.dilation w ≤ p.dilation w ^ (1 + β) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hl.le (le_add_of_nonneg_right hβ.le : (1 : ℝ) ≤ 1 + β)
  have hexp : 1 + β ≤ (2 : ℝ) := by linarith
  have h₂ : p.dilation w ^ (1 + β) ≤ p.dilation w ^ 2 := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hl.le hexp
  have hmul : p.dilation w ^ (1 + β) * t' = t := by
    dsimp only [t', t]
    rw [Real.div_rpow hτ.le hp.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne']
  have hid : t'⁻¹ - t⁻¹ = (p.dilation w ^ (1 + β) - 1) / t := by
    apply (eq_div_iff ht.ne').mpr
    rw [sub_mul, inv_mul_cancel₀ ht.ne', ← hmul, mul_left_comm, inv_mul_cancel₀ ht'.ne', mul_one]
  rw [hid]
  refine ⟨?_, div_le_div_of_nonneg_right (hlow.trans (sub_le_sub h₁ le_rfl)) ht.le,
    div_le_div_of_nonneg_right ?_ ht.le⟩
  · have hfour : p.dilation w ^ 2 ≤ 4 := by nlinarith
    exact hmul.symm.trans_le (mul_le_mul_of_nonneg_right (h₂.trans hfour) ht'.le)
  · rw [p.dilation_sq (hg.trans h)] at h₂
    rw [sub_div, div_self hg.ne']
    exact sub_le_sub h₂ le_rfl

/-- Helper for lem:fixed-continuation. An even boundary consists of its
scale and the two entries left free by the normalization. -/
abbrev Boundary := ℝ × ℝ × ℝ

/-- Helper for lem:fixed-continuation. Independent parameters evaluated on
the prescribed curve `t = τ^(1+β)`. -/
def inputs (β τ : ℝ) : ℝ × ℝ := (τ, τ ^ (1 + β))

/-- Helper for lem:fixed-continuation. One cycle followed by restoration of
the prescribed diagonal, as in eq:general-feedback. -/
def advance (β : ℝ) (z : Boundary) : Boundary :=
  let w := p.output z.2 (inputs β z.1)
  (z.1 / p.dilation w, p.rescaled w)

/-- Helper for lem:fixed-continuation. The prescribed adaptive orbit, starting
at the even reference with an arbitrary positive initial scale. -/
def orbit (β τ₀ : ℝ) : ℕ → Boundary
  | 0 => (τ₀, p.center)
  | j + 1 => p.advance β (orbit β τ₀ j)

/-- Helper for lem:fixed-continuation. The reciprocal power controlling the
linear growth of the cycle index. -/
def clock (β τ : ℝ) : ℝ := (τ ^ (1 + β))⁻¹

/-- Helper for lem:fixed-continuation. A uniform step of the adaptive map.
The state error is measured against the new scale at the next even boundary. -/
private theorem stepBounds {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ r > 0, ∃ B > 0, ∃ l > 0, ∃ L > 0, ∃ ε > 0, ∀ z : Boundary,
      0 < z.1 → z.1 < ε → ‖z.2 - p.center‖ ≤ r →
      let z' := p.advance β z
      0 < z'.1 ∧ z'.1 < z.1 ∧ ‖z'.2 - p.center‖ ≤ r ∧
      ‖z'.2 - p.center‖ ≤ B * z'.1 ^ (1 + β) ∧
      ‖p.oddOutput z.2 (inputs β z.1) - cycleState p.γ p.o‖ ≤ B * z.1 ^ (1 + β) ∧
      l ≤ clock β z'.1 - clock β z.1 ∧ clock β z'.1 - clock β z.1 ≤ L := by
  obtain ⟨r, hr, C, hC, ε, hε, hbound⟩ := p.cycleGrowth hβ hβ'
  let K := 1 + |p.center.1| / p.γ
  have hg := p.gamma_pos
  have hK : 1 ≤ K := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hg.le)
  have hK₀ := zero_lt_one.trans_le hK
  have hD := p.drift_pos
  have hsize : 0 < min ε (min 1 (min (p.γ / C) (r / (K * C)))) := by positivity
  have hB : 0 < 4 * K * C := by positivity
  have hℓ : 0 < p.drift p.center / 2 / (3 * p.γ) := by positivity
  refine ⟨r, hr, 4 * K * C, hB, p.drift p.center / 2 / (3 * p.γ),
    hℓ, C / p.γ, div_pos hC hg, _, hsize, ?_⟩
  intro z hτ hs hx
  let t := z.1 ^ (1 + β)
  let w := p.output z.2 (inputs β z.1)
  have ht : 0 < t := Real.rpow_pos_of_pos hτ _
  obtain ⟨hτε, hrest⟩ := lt_min_iff.mp hs
  obtain ⟨hs₁, hγ, hr'⟩ := (lt_min_iff.mp hrest).imp_right lt_min_iff.mp
  have hle : t ≤ z.1 := (amplitudeBounds hτ hs₁.le hβ hβ').2
  have hmem : z.2 ∈ Metric.closedBall p.center r := by
    rwa [Metric.mem_closedBall, dist_eq_norm]
  obtain ⟨hy, hw, hd⟩ := hbound z.2 hmem z.1 hτ hτε
  have hlow : p.γ < w.1 := sub_pos.mp ((mul_pos (half_pos hD) ht).trans_le hd)
  have hhigh : w.1 - p.γ ≤ C * t := by
    have hb : |w.1 - p.γ| ≤ C * t := by
      simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff] at hw
      exact hw.1
    exact (le_abs_self _).trans hb
  have hCt : C * t ≤ p.γ := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (le_trans hle hγ.le)
  have hl := (p.dilationBounds hlow (hhigh.trans hCt)).1
  have hp := zero_lt_one.trans hl
  have hz : ‖p.rescaled w - p.center‖ ≤ K * (C * t) := p.rescaledBound hw hlow hCt
  obtain ⟨ht', hmin, hmax⟩ := p.inverseAmplitudeBounds hτ hβ hβ' hlow (hhigh.trans hCt)
  have h₄ : 4 * K * C ≥ C := by nlinarith
  refine ⟨div_pos hτ hp, div_lt_self hτ hl, hz.trans ?_, hz.trans ?_,
    hy.trans (mul_le_mul_of_nonneg_right h₄ ht.le), le_trans ?_ hmin, hmax.trans ?_⟩
  · rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (mul_pos hK₀ hC)).mp (hle.trans hr'.le)
  · apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' hC.le) hK₀.le)
    dsimp only [advance, w]
    apply le_of_eq
    ring
  · rw [le_div_iff₀ ht]
    rw [div_mul_eq_mul_div]
    have h₃ : 0 < 3 * p.γ := by positivity
    exact div_le_div_of_nonneg_right hd h₃.le
  · rw [div_le_iff₀ ht, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hhigh hg.le

/-- Helper for lem:fixed-continuation. Linear growth of the reciprocal
power forces the positive scales to vanish. -/
private theorem scaleLimit {β l a : ℝ} {s : ℕ → ℝ}
    (hβ : 0 < β) (hl : 0 < l) (hs : ∀ j, 0 < s j)
    (h : ∀ j : ℕ, a + j * l ≤ clock β (s j)) :
    Tendsto s atTop (𝓝 0) := by
  have hlin : Tendsto (fun j : ℕ ↦ a + j * l) atTop atTop :=
    tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.atTop_mul_const hl)
  have hi := tendsto_atTop_mono h hlin
  have he : 0 < 1 + β := by positivity
  have ht : Tendsto (fun j ↦ s j ^ (1 + β)) atTop (𝓝 0) := by
    simpa only [clock, Pi.inv_def, inv_inv] using hi.inv_tendsto_atTop
  have heq (j : ℕ) : (s j ^ (1 + β)) ^ (1 + β)⁻¹ = s j := by
    rw [← Real.rpow_mul (hs j).le, mul_inv_cancel₀ he.ne', Real.rpow_one]
  simpa only [heq] using ht.rpow_const_nhds_zero (inv_pos.mpr he)

/-- Helper for lem:fixed-continuation. Uniform tube estimates for all cycles
with the same constants for every sufficiently small initial scale. -/
structure Tube (β τ₀ B l L : ℝ) : Prop where
  /-- Helper for lem:fixed-continuation. All scales are positive. -/
  pos : ∀ j, 0 < (p.orbit β τ₀ j).1
  /-- Helper for lem:fixed-continuation. The scales decrease strictly. -/
  decreasing : StrictAnti (fun j ↦ (p.orbit β τ₀ j).1)
  /-- Helper for lem:fixed-continuation. The scales converge to zero. -/
  limit : Tendsto (fun j ↦ (p.orbit β τ₀ j).1) atTop (𝓝 0)
  /-- Helper for lem:fixed-continuation. Even and odd normalized errors. -/
  errors : ∀ j, let z := p.orbit β τ₀ j
    ‖z.2 - p.center‖ ≤ B * z.1 ^ (1 + β) ∧
    ‖p.oddOutput z.2 (inputs β z.1) - cycleState p.γ p.o‖ ≤ B * z.1 ^ (1 + β)
  /-- Helper for lem:fixed-continuation. Upper bound on each clock increment. -/
  increment : ∀ j, clock β (p.orbit β τ₀ (j + 1)).1 - clock β (p.orbit β τ₀ j).1 ≤ L
  /-- Helper for lem:fixed-continuation. Two-sided linear comparison. -/
  growth : ∀ j, clock β τ₀ + j * l ≤ clock β (p.orbit β τ₀ j).1 ∧
    clock β (p.orbit β τ₀ j).1 ≤ clock β τ₀ + j * L

/-- Helper for lem:fixed-continuation. The adaptive cycle never leaves
the invariant neighborhood and satisfies eq:fixed-tube. -/
theorem existsTube {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ B > 0, ∃ l > 0, ∃ L > 0, ∃ ε > 0, ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < ε →
      p.Tube β τ₀ B l L := by
  obtain ⟨r, hr, B, hB, l, hl, L, hL, ε, hε, hstep⟩ := p.stepBounds hβ hβ'
  refine ⟨B, hB, l, hl, L, hL, ε, hε, ?_⟩
  intro τ₀ hτ₀ hs
  let z := p.orbit β τ₀
  have hz : z 0 = (τ₀, p.center) := rfl
  have hinv (j) : 0 < (z j).1 ∧ (z j).1 < ε ∧ ‖(z j).2 - p.center‖ ≤ r := by
    induction j with
    | zero =>
      rw [hz]
      refine ⟨hτ₀, hs, ?_⟩
      simpa only [sub_self, norm_zero] using hr.le
    | succ j ih =>
      have h := hstep (z j) ih.1 ih.2.1 ih.2.2
      exact ⟨h.1, h.2.1.trans ih.2.1, h.2.2.1⟩
  have hnext (j) := hstep (z j) (hinv j).1 (hinv j).2.1 (hinv j).2.2
  have hg (j : ℕ) : clock β τ₀ + j * l ≤ clock β (z j).1 ∧
      clock β (z j).1 ≤ clock β τ₀ + j * L := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      have hdiff : l ≤ clock β (z (j + 1)).1 - clock β (z j).1 ∧
          clock β (z (j + 1)).1 - clock β (z j).1 ≤ L := (hnext j).2.2.2.2.2
      rw [Nat.cast_succ]
      constructor
      · linarith only [ih.1, hdiff.1]
      · linarith only [ih.2, hdiff.2]
  refine ⟨fun j ↦ (hinv j).1, strictAnti_nat_of_succ_lt (fun j ↦ (hnext j).2.1),
    scaleLimit hβ hl (fun j ↦ (hinv j).1) (fun j ↦ (hg j).1), ?_, fun j ↦ (hnext j).2.2.2.2.2.2, hg⟩
  intro j
  refine ⟨?_, (hnext j).2.2.2.2.1⟩
  cases j with
  | zero =>
    simp only [orbit, sub_self, norm_zero]
    exact mul_nonneg hB.le (Real.rpow_nonneg hτ₀.le _)
  | succ j => exact (hnext j).2.2.2.1

/-- Helper for lem:fixed-continuation. The symmetric reconstruction used in
the single-step limit agrees with the explicit two-by-two matrix. -/
theorem stateEntries (x : State) :
    stateMatrix x = RealSymmetric2.matrix x.1 x.2.1 x.2.2 := by
  have h := stateMatrix_entries _ (RealSymmetric2.matrix_isHermitian x.1 x.2.1 x.2.2)
  simpa [RealSymmetric2.matrix_eq] using h

/-- Helper for lem:fixed-continuation. Entrywise description of the inverse
scale congruence for the raw polar Hessian. -/
theorem rawEntries (x : State) (τ : ℝ) :
    rawMatrix x τ = RealSymmetric2.matrix (x.1 / τ ^ 2) (x.2.1 / τ) x.2.2 := by
  rw [rawMatrix_eq_congruence, stateEntries]
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [RealSymmetric2.matrix_eq, Normalized.invScaleMatrix_def,
    Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  all_goals ring

/-- Helper for lem:fixed-continuation. The exact unnormalized DFP update
is obtained by undoing the common scale after a single stage. -/
theorem rawStage (x : State) {τ : ℝ} (hτ : 0 < τ) (a ζ η : ℝ) :
    rawMatrix (Normalized.stage a τ x ζ η) τ =
      DFP.Polar.matrixStep (rawMatrix x τ) (a * τ) ζ η := by
  rw [rawMatrix_eq_congruence, ← stageMatrix_eq_stateMatrix,
    ← scaledRawUpdate_eq_stageMatrix a x hτ]
  have h : Normalized.invScaleMatrix τ * Normalized.scaleMatrix τ = 1 := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Normalized.invScaleMatrix_def, Normalized.scaleMatrix_def,
      Matrix.mul_apply, Fin.sum_univ_two, hτ.ne']
  have h' := mul_eq_one_comm.mp h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_assoc, h',
    Matrix.mul_one]

/-- Helper for lem:fixed-continuation. The raw slope is the scaled slope
times the common cycle scale. -/
theorem rawSlope (x : State) (τ : ℝ) :
    DFP.Polar.omegaOf (rawMatrix x τ) = τ * Normalized.slope x := by
  rw [rawEntries, DFP.Polar.omegaOf_def, Normalized.slope_def]
  simp [RealSymmetric2.matrix_eq, div_eq_mul_inv]
  ring

/-- Helper for lem:fixed-continuation. The congruence used to define the
next scale leaves the physical polar matrix unchanged. -/
theorem rawRescale {w : State} (hw : 0 < w.1) (τ : ℝ) :
    rawMatrix (p.γ, p.rescaled w) (τ / p.dilation w) = rawMatrix w τ := by
  have hg := p.gamma_pos
  have hd : 0 < p.dilation w := Real.sqrt_pos.mpr (div_pos hw hg)
  rw [rawEntries, rawEntries, rescaled]
  dsimp only
  congr 1
  · rw [div_pow, p.dilation_sq hw, div_div_eq_mul_div]
    field_simp
  · rw [div_div_div_cancel_right₀ hd.ne']

/-- Helper for lem:fixed-continuation. The polar matrix at the even boundary. -/
def evenMatrix (z : Boundary) := rawMatrix (p.γ, z.2) z.1

/-- Helper for lem:fixed-continuation. The intervening odd polar matrix. -/
def oddMatrix (β : ℝ) (z : Boundary) := rawMatrix (p.oddOutput z.2 (inputs β z.1)) z.1

/-- Helper for lem:fixed-continuation. The adaptive turn, scaling rule and
two raw DFP updates hold for a step with positive incoming and outgoing scales. -/
theorem rawCycle (β : ℝ) (z : Boundary) (hz : 0 < z.1) (hn : 0 < (p.advance β z).1) :
    let ζ := Real.exp (-(z.1 ^ (1 + β)))
    let Z := p.evenMatrix z
    let Y := p.oddMatrix β z
    z.1 = Real.sqrt (p.γ / Z 0 0) ∧
    p.firstTurn z.2 * z.1 = DFP.Polar.omegaOf Z - p.o * z.1 ∧
    Y = DFP.Polar.matrixStep Z (DFP.Polar.omegaOf Z - p.o * z.1) 1 ζ ∧
    p.evenMatrix (p.advance β z) = DFP.Polar.matrixStep Y (p.secondTurn * z.1) ζ 1 := by
  intro ζ Z Y
  have hg := p.gamma_pos
  have hs : p.firstTurn z.2 * z.1 = DFP.Polar.omegaOf Z - p.o * z.1 := by
    dsimp only [Z, evenMatrix]
    rw [firstTurn, rawSlope]
    ring
  refine ⟨?_, hs, ?_, ?_⟩
  · have hval : Z 0 0 = p.γ / z.1 ^ 2 := by
      simp [Z, evenMatrix, rawEntries, RealSymmetric2.matrix_eq]
    rw [hval, div_div_eq_mul_div, mul_div_cancel_left₀ _ hg.ne', Real.sqrt_sq hz.le]
  · rw [← hs]
    exact rawStage _ hz _ _ _
  · let w := p.output z.2 (inputs β z.1)
    have hp : 0 < p.dilation w := by
      by_contra! h
      exact hn.not_ge (div_nonpos_of_nonneg_of_nonpos hz.le h)
    have hw : 0 < w.1 := by
      have hr : 0 < w.1 / p.γ := Real.sqrt_pos.mp hp
      rwa [lt_div_iff₀ hg, zero_mul] at hr
    exact (p.rawRescale hw z.1).trans (rawStage _ hz _ _ _)

open DFP.Polar.StageFeasibility (regularState regularState_def eventually_regularState)

/-- Helper for lem:fixed-continuation. Strict feasibility of a raw
polar step in the original matrix variables. -/
def Feasible (Z : Matrix (Fin 2) (Fin 2) ℝ) (δ ζ η : ℝ) : Prop :=
  Z.PosDef ∧ 0 < Z 0 1 ∧ 0 < δ ∧ δ < Real.pi ∧
    0 < DFP.Polar.radiusRatioOf Z δ ∧ 0 < DFP.Polar.sigmaOf Z δ ζ η

/-- Helper for lem:fixed-continuation. Strict regularity of a normalized state
gives positive definiteness and a positive off-diagonal in raw coordinates. -/
theorem rawRegular {x : State} (h : regularState x) {τ : ℝ} (ht : 0 < τ) :
    (rawMatrix x τ).PosDef ∧ 0 < rawMatrix x τ 0 1 := by
  obtain ⟨ha, hb, hc⟩ := (regularState_def x).mp h
  rw [rawEntries]
  have hd : 0 < x.1 / τ ^ 2 * x.2.2 - (x.2.1 / τ) ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, ← sub_div]
    exact div_pos hc (sq_pos_of_pos ht)
  have hp := DFP.Polar.StageFeasibility.stateMatrix_posDef
    (x.1 / τ ^ 2, x.2.1 / τ, x.2.2) (div_pos ha (sq_pos_of_pos ht)) hd
  rw [DFP.Polar.StageFeasibility.stateMatrix_def] at hp
  refine ⟨hp, ?_⟩
  simpa [RealSymmetric2.matrix_eq] using div_pos hb ht

/-- Helper for lem:fixed-continuation. Each positive reference parameter
defines a regular limiting state. -/
theorem regularReference {c : ℝ} (hc : 0 < c) : regularState (cycleState p.γ c) := by
  rw [regularState_def, cycleState_apply]
  refine ⟨p.gamma_pos, mul_pos p.gamma_pos hc, ?_⟩
  dsimp only
  linarith only [p.gamma_pos]

/-- Helper for lem:fixed-continuation. Raw positive-scale steps are feasible
near a regular zero-scale state with unit multipliers and a positive turn. -/
private theorem nearbyFeasible {E : Type*} [TopologicalSpace E] {z : E} {X : E → State}
    {a τ ζ η : E → ℝ} (hX : ContinuousAt X z) (ha : ContinuousAt a z)
    (hτ : ContinuousAt τ z) (hζ : ContinuousAt ζ z) (hη : ContinuousAt η z)
    (hx : regularState (X z)) (ha₀ : 0 < a z) (hτ₀ : τ z = 0)
    (hζ₀ : ζ z = 1) (hη₀ : η z = 1) :
    ∀ᶠ y in 𝓝 z, 0 < τ y →
      Feasible (rawMatrix (X y) (τ y)) (a y * τ y) (ζ y) (η y) := by
  have hc := ((regularState_def _).mp hx).2.1.ne'
  have hslope : ContinuousAt (fun y ↦ Normalized.slope (X y)) z := by
    simp only [Normalized.slope_def]
    exact hX.snd.snd.div hX.snd.fst hc
  have hr : ContinuousAt (fun y ↦ ratio (X y) (a y) (τ y)) z := by
    unfold ratio
    fun_prop
  have hsinc := Real.continuous_sinc.continuousAt.comp (ha.mul hτ)
  have hf : ContinuousAt (fun y ↦ Normalized.sinFactor (a y) (τ y)) z := by
    simp only [Normalized.sinFactor_def, Normalized.stageAngle_def]
    exact ha.mul hsinc
  have hf₀ : Normalized.sinFactor (a z) (τ z) ≠ 0 := by
    simpa [Normalized.sinFactor_def, Normalized.stageAngle_def, hτ₀] using ha₀.ne'
  have hcot : ContinuousAt (fun y ↦ Normalized.cotFactor (a y) (τ y)) z := by
    simp only [Normalized.cotFactor_def, Normalized.stageAngle_def]
    exact (Real.continuous_cos.continuousAt.comp (ha.mul hτ)).div hf hf₀
  have hσ : ContinuousAt (fun y ↦ Normalized.stageSigma (a y) (τ y) (X y) (ζ y) (η y)) z := by
    simp only [Normalized.stageSigma_def, Normalized.stepV_def, Normalized.stepW_def,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    fun_prop
  have hσ₀ : 0 < Normalized.stageSigma (a z) (τ z) (X z) (ζ z) (η z) := by
    simp [hτ₀, hζ₀, hη₀, stageSigma_zero]
  have hr₀ : 0 < ratio (X z) (a z) (τ z) := by simp [ratio, hτ₀]
  have hπ : a z * τ z < Real.pi := by simpa [hτ₀] using Real.pi_pos
  filter_upwards [eventually_regularState hX hx, ha.eventually (Ioi_mem_nhds ha₀),
    (ha.mul hτ).eventually (Iio_mem_nhds hπ), hr.eventually (Ioi_mem_nhds hr₀),
    hσ.eventually (Ioi_mem_nhds hσ₀)] with y hy hya hyπ hyr hyσ
  intro ht
  obtain ⟨hZ, hC⟩ := rawRegular hy ht
  refine ⟨hZ, hC, mul_pos hya ht, hyπ, ?_, ?_⟩
  · rw [DFP.Polar.radiusRatioOf_def, rawSlope]
    exact hyr
  · have he := Normalized.stageSigma_eq_sigmaOf (a y) (τ y) (rawMatrix (X y) (τ y))
      (ζ y) (η y) ht
    rw [coordinates_rawMatrix _ ht, Normalized.stageAngle_def] at he
    rwa [← he]

/-- Helper for lem:fixed-continuation. Both phases of a boundary are feasible. -/
def FeasibleCycle (β : ℝ) (z : Boundary) : Prop :=
  let ζ := Real.exp (-(z.1 ^ (1 + β)))
  Feasible (p.evenMatrix z) (p.firstTurn z.2 * z.1) 1 ζ ∧
    Feasible (p.oddMatrix β z) (p.secondTurn * z.1) ζ 1

/-- Helper for lem:fixed-continuation. Substitution of the scale and
amplitude into a continuous two-parameter stage preserves continuity at
the limiting boundary. -/
private theorem continuousAtBoundaryInput {F : Type*} [TopologicalSpace F]
    {f : ℝ × ℝ → ℝ × ℝ → F} {β : ℝ} (hβ : 0 < β)
    (hf : ContinuousAt (Function.uncurry f) (p.center, 0)) :
    ContinuousAt (fun z : Boundary ↦ f z.2 (inputs β z.1)) (0, p.center) := by
  have he : 0 < 1 + β := by positivity
  have ht : ContinuousAt (fun z : Boundary ↦ z.1 ^ (1 + β)) (0, p.center) := by
    fun_prop (disch := positivity)
  have hu : ContinuousAt (fun z : Boundary ↦ (z.2, inputs β z.1)) (0, p.center) :=
    continuousAt_snd.prodMk (continuousAt_fst.prodMk ht)
  have hu₀ : (p.center, inputs β 0) = (p.center, 0) := by
    rw [inputs, Real.zero_rpow he.ne']
    rfl
  exact hf.comp_of_eq hu hu₀

/-- Helper for lem:fixed-continuation. The odd state is continuous at
zero scale, where its value is the reference state of the second phase. -/
theorem oddOutputAtCenter {β : ℝ} (hβ : 0 < β) :
    ContinuousAt (fun z : Boundary ↦ p.oddOutput z.2 (inputs β z.1)) (0, p.center) ∧
      p.oddOutput p.center (inputs β 0) = cycleState p.γ p.o := by
  have hc : 0 < p.center.1 := mul_pos p.gamma_pos (p.odd_pos.trans p.lt)
  constructor
  · exact p.continuousAtBoundaryInput hβ (p.oddOutput_analytic hc p.firstTurn_pos).continuousAt
  · have he : 0 < 1 + β := by positivity
    have hi : inputs β 0 = 0 := by
      rw [inputs, Real.zero_rpow he.ne']
      rfl
    rw [hi, oddOutput_zero]

/-- Helper for lem:fixed-continuation. One common neighborhood suffices for
the two stages with the state-dependent first turn. -/
theorem eventuallyFeasible {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ z in 𝓝 ((0, p.center) : Boundary), 0 < z.1 → p.FeasibleCycle β z := by
  let z₀ : Boundary := (0, p.center)
  have hc : 0 < p.center.1 := mul_pos p.gamma_pos (p.odd_pos.trans p.lt)
  have he : 0 < 1 + β := by positivity
  have ht : ContinuousAt (fun z : Boundary ↦ z.1 ^ (1 + β)) z₀ := by
    fun_prop (disch := positivity)
  have hzero : z₀.1 ^ (1 + β) = 0 := Real.zero_rpow he.ne'
  have hζ : ContinuousAt (fun z : Boundary ↦ Real.exp (-(z.1 ^ (1 + β)))) z₀ :=
    Real.continuous_exp.continuousAt.comp ht.neg
  have hζ₀ : Real.exp (-(z₀.1 ^ (1 + β))) = 1 := by rw [hzero, neg_zero, Real.exp_zero]
  have hX : ContinuousAt (fun z : Boundary ↦ (p.γ, z.2)) z₀ :=
    continuousAt_const.prodMk continuousAt_snd
  have ha : ContinuousAt (fun z : Boundary ↦ p.firstTurn z.2) z₀ := by
    simp only [firstTurn, Normalized.slope_def]
    fun_prop (disch := exact hc.ne')
  have hx : regularState (p.γ, z₀.2) := by
    have h := p.regularReference (p.odd_pos.trans p.lt)
    rwa [cycleState_apply] at h
  have h₁ := nearbyFeasible hX ha continuousAt_fst (continuousAt_const (y := (1 : ℝ)))
    hζ hx p.firstTurn_pos rfl rfl hζ₀
  obtain ⟨hy, hy₀⟩ := p.oddOutputAtCenter hβ
  have hreg : regularState (p.oddOutput p.center (inputs β 0)) := by
    rw [hy₀]
    exact p.regularReference p.odd_pos
  have h₂ := nearbyFeasible hy (continuousAt_const (y := p.secondTurn)) continuousAt_fst
    hζ (continuousAt_const (y := (1 : ℝ))) hreg p.return_pos rfl hζ₀ rfl
  filter_upwards [h₁, h₂] with z hz hz' ht'
  exact ⟨hz ht', hz' ht'⟩

/-- Helper for lem:fixed-continuation. Every neighborhood of the limiting
even boundary contains the entire orbit when the initial scale is small. -/
theorem uniformOrbit {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) {P : Boundary → Prop}
    (hP : ∀ᶠ z in 𝓝 ((0, p.center) : Boundary), P z) :
    ∃ B > 0, ∃ l > 0, ∃ L > 0, ∃ ε > 0, ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < ε →
      p.Tube β τ₀ B l L ∧ ∀ j, P (p.orbit β τ₀ j) := by
  obtain ⟨B, hB, l, hl, L, hL, ε, hε, htube⟩ := p.existsTube hβ hβ'
  obtain ⟨δ, hδ, hn⟩ := Metric.eventually_nhds_iff.mp hP
  have hsize : 0 < min ε (min 1 (min δ (δ / B))) := by positivity
  refine ⟨B, hB, l, hl, L, hL, _, hsize, ?_⟩
  intro τ₀ hτ₀ hs
  obtain ⟨hε₀, hrest⟩ := lt_min_iff.mp hs
  obtain ⟨hs₁, hδ₀, hB₀⟩ := (lt_min_iff.mp hrest).imp_right lt_min_iff.mp
  have ht := htube τ₀ hτ₀ hε₀
  refine ⟨ht, ?_⟩
  intro j
  have hle : (p.orbit β τ₀ j).1 ≤ τ₀ := ht.decreasing.antitone (Nat.zero_le j)
  apply hn
  rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero,
    Real.norm_eq_abs, abs_of_pos (ht.pos j)]
  refine max_lt (hle.trans_lt hδ₀) ((ht.errors j).1.trans_lt ?_)
  have hpow := (amplitudeBounds (ht.pos j) (hle.trans hs₁.le) hβ hβ').2
  rw [mul_comm, ← lt_div_iff₀ hB]
  exact (hpow.trans hle).trans_lt hB₀

/-- Helper for lem:fixed-continuation. At every sufficiently small starting
scale both physical stages remain feasible for all time. The even and odd
normalized errors are bounded by `B τⱼ^(1+β)` and the reciprocal amplitudes
lie between affine bounds with positive slopes. See `rawCycle` for
the exact two unnormalized updates and the scale rule. -/
theorem continuation {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ B > 0, ∃ l > 0, ∃ L > 0, ∃ ε > 0, ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < ε →
      p.Tube β τ₀ B l L ∧ ∀ j, p.FeasibleCycle β (p.orbit β τ₀ j) := by
  obtain ⟨B, hB, l, hl, L, hL, ε, hε, horbit⟩ :=
    p.uniformOrbit hβ hβ' (p.eventuallyFeasible hβ)
  refine ⟨B, hB, l, hl, L, hL, ε, hε, ?_⟩
  intro τ₀ hτ₀ hs
  obtain ⟨ht, hp⟩ := horbit τ₀ hτ₀ hs
  exact ⟨ht, fun j ↦ hp j (ht.pos j)⟩

/-- Helper for eq:fixed-tube. Applying the common diagonal scaling to
a raw matrix recovers the symmetric matrix encoded by its state. -/
theorem scaleRawMatrix (x : State) {τ : ℝ} (ht : 0 < τ) :
    Normalized.scaleMatrix τ * rawMatrix x τ * Normalized.scaleMatrix τ = stateMatrix x := by
  have hh := RealSymmetric2.matrix_isHermitian (x.1 / τ ^ 2) (x.2.1 / τ) x.2.2
  rw [← Normalized.coordinates_eq_scaleMatrix_mul τ (rawMatrix x τ) hh,
    coordinates_rawMatrix x ht, stateEntries]

open scoped Matrix.Norms.L2Operator

/-- Helper for eq:fixed-tube. Both scaled polar matrices satisfy the tube
estimates in spectral norm with a common constant independent of the
initial scale, index, and choice of reference. -/
theorem spectralErrors :
    ∃ K ≥ (1 : ℝ), ∀ (q : Reference) {β τ B l L : ℝ}, q.Tube β τ B l L →
      ∀ j, let z := q.orbit β τ j
           let S := Normalized.scaleMatrix z.1
           let R := K * B * z.1 ^ (1 + β)
           ‖S * q.evenMatrix z * S - stateMatrix (q.γ, q.center)‖ ≤ R ∧
           ‖S * q.oddMatrix β z * S - stateMatrix (cycleState q.γ q.o)‖ ≤ R := by
  obtain ⟨K, hK, hnorm⟩ := stateMatrixBound
  refine ⟨K, hK, ?_⟩
  intro q β τ B l L ht j
  obtain ⟨he, ho⟩ := ht.errors j
  have hk := zero_le_one.trans hK
  dsimp only [evenMatrix, oddMatrix]
  rw [scaleRawMatrix _ (ht.pos j), scaleRawMatrix _ (ht.pos j), mul_assoc K]
  constructor
  · apply (hnorm _ _).trans
    apply mul_le_mul_of_nonneg_left _ hk
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      max_eq_right (norm_nonneg _)]
    exact he
  · exact (hnorm _ _).trans (mul_le_mul_of_nonneg_left ho hk)

end Reference

/-- Helper for thm:concrete. The numerical parameters satisfy the positivity
and ordering conditions of eq:fixed-family. -/
theorem concreteConditions :
    0 < (9 / 4 : ℝ) ∧ 0 < (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) < 2 / 3 ∧
      0 < (1 / 3 : ℝ) + 1 / (9 / 4 * (1 / 3)) - 2 / 3 := by
  norm_num

/-- Helper for thm:concrete. The fixed parameter choice from eq:fixed-family. -/
def concrete : Reference :=
  ⟨9 / 4, 2 / 3, 1 / 3, concreteConditions.1, concreteConditions.2.1,
    concreteConditions.2.2.1, concreteConditions.2.2.2⟩

/-- Helper for thm:concrete. The normalized turns both start at one, the
net drift is `3/2`, and both Wolfe ratio pairs have strict margins. -/
theorem concreteValues :
    concrete.firstTurn concrete.center = 1 ∧ concrete.secondTurn = 1 ∧
    concrete.drift concrete.center = 3 / 2 ∧
    concrete.o / Normalized.slope (concrete.γ, concrete.center) = 1 / 4 ∧
    concrete.e / Normalized.slope (cycleState concrete.γ concrete.o) = 2 / 5 := by
  rw [concrete.drift_center, concrete.evenSlope, Estimates.slope_eq_original,
    slope_cycleState concrete.gamma_pos.ne' concrete.odd_pos.ne']
  norm_num [Reference.firstTurn, Reference.center, Reference.secondTurn,
    Normalized.slope_def, concrete]

/-- Helper for thm:concrete. For every sufficiently small initial scale
the manuscript's specific matrices undergo the prescribed positive steps
with `β = 1/2`, preserving the invariant tube for all cycle indices. -/
theorem concreteContinuation :
    ∃ B > 0, ∃ l > 0, ∃ L > 0, ∃ ε > 0, ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ < ε →
      concrete.Tube (1 / 2) τ₀ B l L ∧
      ∀ j, concrete.FeasibleCycle (1 / 2) (concrete.orbit (1 / 2) τ₀ j) := by
  apply concrete.continuation
  · norm_num
  · norm_num

namespace Reference

/-- Helper for lem:fixed-continuation. If an observable is constant along
the zero-parameter slice, a perturbation of the incoming free entries
proportional to the amplitude leaves its first derivative unchanged. -/
private theorem amplitudeDerivative {f : (ℝ × ℝ) → ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} {c d : ℝ} (hf : DifferentiableAt ℝ (Function.uncurry f) (x, 0))
    (hc : ∀ y, f y 0 = c) (hd : HasDerivAt (fun t : ℝ ↦ f x (0, t)) d 0)
    (v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v) (0, t)) d 0 := by
  let J := fderiv ℝ (Function.uncurry f) (x, 0)
  have hx : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hu : HasDerivAt (fun t : ℝ ↦ ((0, t) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  have hj : HasFDerivAt (Function.uncurry f) J (x + (0 : ℝ) • v, 0) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  have hfst : J (v, 0) = 0 := by
    have h := hj.comp_hasDerivAt (f := fun t : ℝ ↦ (x + t • v, (0 : ℝ × ℝ))) 0
      (hx.prodMk (hasDerivAt_const 0 (0 : ℝ × ℝ)))
    apply h.unique
    simpa only [Function.comp_def, Function.uncurry, hc] using hasDerivAt_const (0 : ℝ) c
  have hsnd : J (0, 0, 1) = d :=
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const (0 : ℝ) x).prodMk hu) rfl).unique hd
  have hsum : J (v, 0, 1) = d := by
    have he : (v, ((0, 1) : ℝ × ℝ)) = (v, (0 : ℝ × ℝ)) + (0, 0, 1) := by simp
    rw [he, map_add, hfst, hsnd, zero_add]
  rw [← hsum]
  exact hj.comp_hasDerivAt (f := fun t : ℝ ↦ (x + t • v, ((0, t) : ℝ × ℝ))) 0 (hx.prodMk hu)

/-- Helper for lem:fixed-continuation. Uniform second-order expansion on
a tube of width `B t`. The direction of the state displacement ranges over
a compact ball, while symmetry removes the scale derivative. -/
private theorem tubeTaylor {f : (ℝ × ℝ) → ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} {c d : ℝ} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, 0))
    (hc : ∀ y, f y 0 = c) (he : ∀ s : ℝ, f x (-s, 0) = f x (s, 0))
    (hd : HasDerivAt (fun t : ℝ ↦ f x (0, t)) d 0) (B : ℝ) :
    ∃ C > 0, ∃ ε > 0, ∀ y : ℝ × ℝ, ∀ s t : ℝ, 0 < t → ‖(s, t)‖ < ε →
      ‖y - x‖ ≤ B * t → |f y (s, t) - c - t * d| ≤ C * (s ^ 2 + t ^ 2) := by
  let K := Metric.closedBall (0 : ℝ × ℝ) B
  let g := fun (v u : ℝ × ℝ) ↦ f (x + u.2 • v) u
  have hj (v : ℝ × ℝ) : ContDiffAt ℝ 2 (Function.uncurry g) (v, 0) := by
    let a := fun z : (ℝ × ℝ) × ℝ × ℝ ↦ (x + z.2.2 • z.1, z.2)
    have ha : ContDiffAt ℝ 2 a (v, 0) := by
      dsimp only [a]
      fun_prop
    have hzero : a (v, 0) = (x, 0) := by simp [a]
    have hy : ContDiffAt ℝ 2 (Function.uncurry f) (a (v, 0)) := by rwa [hzero]
    exact hy.comp _ ha
  have hdg (v : ℝ × ℝ) : DifferentiableAt ℝ (g v) 0 :=
    ((hj v).differentiableAt two_ne_zero).comp 0 (f := fun u : ℝ × ℝ ↦ (v, u))
      ((differentiableAt_const v).prodMk differentiableAt_id)
  have hscale (v : ℝ × ℝ) (_ : v ∈ K) : fderiv ℝ (g v) 0 (1, 0) = 0 := by
    apply Estimates.fderiv_scale_eq_zero_of_even (hdg v)
    intro s
    simp only [g, zero_smul, add_zero, he]
  have hindex (v : ℝ × ℝ) (_ : v ∈ K) : fderiv ℝ (g v) 0 (0, 1) = d := by
    have path := (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have h := (hdg v).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ ↦ ((0, t) : ℝ × ℝ)) 0 path
    exact h.unique (amplitudeDerivative (hf.differentiableAt two_ne_zero) hc hd v)
  obtain ⟨C, hC, ε, hε, hbound⟩ := Estimates.uniformScalarTaylorBound
    (g := fun _ ↦ d) (isCompact_closedBall (0 : ℝ × ℝ) B) (fun v _ ↦ hj v) hscale hindex
  refine ⟨C, hC, ε, hε, ?_⟩
  intro y s t ht hs hy
  let v := t⁻¹ • (y - x)
  have hv : v ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos ht, ← div_eq_inv_mul]
    exact (div_le_iff₀ ht).mpr hy
  have hv' : x + t • v = y := by
    dsimp only [v]
    rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
  simpa only [g, hv', Prod.snd_zero, zero_smul, add_zero, hc] using hbound v hv s t hs

variable (p : Reference)

/-- Helper for lem:fixed-continuation. On the adaptive tube the first-order
term of a smooth scalar observable constant at zero parameters has a
uniform remainder bounded by the square of the current scale. -/
theorem uniformExpansion {f : (ℝ × ℝ) → ℝ × ℝ → ℝ} {c d β : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (p.center, 0))
    (hc : ∀ y, f y 0 = c) (he : ∀ s : ℝ, f p.center (-s, 0) = f p.center (s, 0))
    (hd : HasDerivAt (fun t : ℝ ↦ f p.center (0, t)) d 0)
    (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let z := p.orbit β τ j
      |f z.2 (inputs β z.1) - c - z.1 ^ (1 + β) * d| ≤ C * z.1 ^ 2 := by
  obtain ⟨B, _, _, _, _, _, δ, hδ, ho⟩ := p.existsTube hβ hβ'
  obtain ⟨C, hC, ε, hε, h⟩ := tubeTaylor hf hc he hd B
  refine ⟨2 * C, mul_pos zero_lt_two hC, min δ (min ε 1),
    lt_min hδ (lt_min hε zero_lt_one), ?_⟩
  intro τ hτ hs j z
  obtain ⟨hδ', hε', hτ₁⟩ := (lt_min_iff.mp hs).imp_right lt_min_iff.mp
  have ht := ho τ hτ hδ'
  have hpos : 0 < z.1 := ht.pos j
  have hu : z.1 ≤ τ := ht.decreasing.antitone (Nat.zero_le j)
  have hv := Real.rpow_pos_of_pos hpos (1 + β)
  have hle := (amplitudeBounds hpos (hu.trans hτ₁.le) hβ hβ').2
  have hn : ‖(z.1, z.1 ^ (1 + β))‖ < ε := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv, abs_of_pos hpos]
    exact max_lt (hu.trans_lt hε') ((hle.trans hu).trans_lt hε')
  apply (h z.2 _ _ hv hn (ht.errors j).1).trans
  rw [mul_assoc, two_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hv.le hle 2)) hC.le

/-- Helper for lem:fixed-continuation. The quotient of the outgoing
and incoming scales, as a function of the two independent parameters. -/
def scaleRatio (x u : ℝ × ℝ) : ℝ := (p.dilation (p.output x u))⁻¹

/-- Helper for lem:fixed-continuation. Normalization leaves unit scale ratio
at zero parameters, independently of the incoming free entries. -/
theorem scaleRatio_zero (x : ℝ × ℝ) : p.scaleRatio x 0 = 1 := by
  rw [scaleRatio, dilation, output_zero, div_self p.gamma_pos.ne', Real.sqrt_one, inv_one]

/-- Helper for lem:fixed-continuation. The scale ratio is analytic at
the even reference, where the updated first entry is strictly positive. -/
theorem scaleRatioAnalytic :
    AnalyticAt ℝ (Function.uncurry p.scaleRatio) (p.center, 0) := by
  have hc : 0 < p.center.1 := mul_pos p.gamma_pos (p.odd_pos.trans p.lt)
  have hf := p.output_analytic hc p.firstTurn_pos
  have hh : (p.output p.center 0).1 / p.γ = 1 := by
    rw [p.output_zero, div_self p.gamma_pos.ne']
  have hs : Real.sqrt ((p.output p.center 0).1 / p.γ) ≠ 0 := by
    rw [hh, Real.sqrt_one]
    exact one_ne_zero
  exact (((analyticAt_fst.comp hf).div_const).sqrt (hh.trans_ne one_ne_zero)).inv hs

/-- Helper for lem:fixed-continuation. The diagonal gain `2D` gives
the amplitude derivative `-D / γ` of the scale ratio. -/
theorem scaleRatioDerivative :
    HasDerivAt (fun t : ℝ ↦ p.scaleRatio p.center (0, t)) (-(p.drift p.center / p.γ)) 0 := by
  have hc : 0 < p.center.1 := mul_pos p.gamma_pos (p.odd_pos.trans p.lt)
  have hh : (p.output p.center (0, 0)).1 / p.γ = 1 := by
    have hzero : ((0, 0) : ℝ × ℝ) = 0 := rfl
    rw [hzero, p.output_zero, div_self p.gamma_pos.ne']
  have hs : Real.sqrt ((p.output p.center (0, 0)).1 / p.γ) ≠ 0 := by
    rw [hh, Real.sqrt_one]
    exact one_ne_zero
  have h := (((p.output_deriv hc p.firstTurn_pos).div_const p.γ).sqrt
    (hh.trans_ne one_ne_zero)).inv hs
  have hcoef : -(2 * p.drift p.center / p.γ / (2 * 1)) / 1 ^ 2 = -(p.drift p.center / p.γ) := by
    ring
  rw [hh, Real.sqrt_one, hcoef] at h
  exact h

/-- Helper for lem:fixed-continuation. The exact scale quotient on the
orbit is obtained from the common-scale output before renormalization. -/
theorem scaleRatio_eq {β τ : ℝ} (j : ℕ) (h : 0 < (p.orbit β τ j).1) :
    let z := p.orbit β τ j
    (p.orbit β τ (j + 1)).1 / z.1 = p.scaleRatio z.2 (inputs β z.1) := by
  dsimp only [orbit, advance, scaleRatio]
  rw [div_right_comm, div_self h.ne', one_div]

/-- Helper for lem:fixed-continuation. The uniform expansion of the
scale quotient in eq:scale-asymptotics, with the exact drift coefficient. -/
theorem scaleExpansion {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let s := (p.orbit β τ j).1
      |(p.orbit β τ (j + 1)).1 / s - 1 + p.drift p.center / p.γ * s ^ (1 + β)| ≤
        C * s ^ 2 := by
  have he (s : ℝ) : p.scaleRatio p.center (-s, 0) = p.scaleRatio p.center (s, 0) := by
    simp only [scaleRatio, output, oddOutput, Normalized.stage_neg]
  obtain ⟨C, hC, ε, hε, hexp⟩ := p.uniformExpansion p.scaleRatioAnalytic.contDiffAt
    p.scaleRatio_zero he p.scaleRatioDerivative hβ hβ'
  obtain ⟨_, _, _, _, _, _, δ, hδ, ht⟩ := p.existsTube hβ hβ'
  refine ⟨C, hC, min ε δ, lt_min hε hδ, ?_⟩
  intro τ hτ hs j
  obtain ⟨hε', hδ'⟩ := lt_min_iff.mp hs
  dsimp only
  rw [p.scaleRatio_eq j ((ht τ hτ hδ').pos j)]
  simpa only [mul_neg, sub_neg_eq_add, mul_comm (p.drift p.center / p.γ)] using
    hexp τ hτ hε' j

/-- Helper for lem:fixed-continuation. A quadratic scale error becomes
negligible after division by the amplitude when `β < 1`. -/
private theorem scaleDefectLimit {s : ℕ → ℝ} {β D C : ℝ}
    (hβ : β < 1) (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop (𝓝 0))
    (hb : ∀ k, |s (k + 1) / s k - 1 + D * s k ^ (1 + β)| ≤ C * s k ^ 2) :
    Tendsto (fun k ↦ (s (k + 1) / s k - 1) / s k ^ (1 + β)) atTop (𝓝 (-D)) := by
  have hlim := (ht.rpow_const_nhds_zero (sub_pos.mpr hβ)).const_mul C
  rw [mul_zero] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hlim
  intro k
  have hv := Real.rpow_pos_of_pos (hs k) (1 + β)
  have he : 1 - β = (2 : ℝ) - (1 + β) := by ring
  have hadd : (s (k + 1) / s k - 1) / s k ^ (1 + β) + D =
      (s (k + 1) / s k - 1 + D * s k ^ (1 + β)) / s k ^ (1 + β) := by
    rw [add_div, mul_div_cancel_right₀ _ hv.ne']
  rw [Real.norm_eq_abs, sub_neg_eq_add, hadd, abs_div,
    abs_of_pos hv, he, Real.rpow_sub (hs k), Real.rpow_two, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hb k) hv.le

/-- Helper for lem:fixed-continuation. The derivative of the reciprocal
power at one converts relative scale drift into a clock increment. -/
private theorem incrementLimit {s : ℕ → ℝ} {β D : ℝ}
    (hβ : 0 < β) (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop (𝓝 0))
    (hm : StrictAnti s)
    (hd : Tendsto (fun k ↦ (s (k + 1) / s k - 1) / s k ^ (1 + β)) atTop (𝓝 (-D))) :
    Tendsto (fun k ↦ clock β (s (k + 1)) - clock β (s k)) atTop (𝓝 ((1 + β) * D)) := by
  let a := fun k ↦ s (k + 1) / s k
  have he : 0 < 1 + β := by positivity
  have hv (k) := Real.rpow_pos_of_pos (hs k) (1 + β)
  have hd' : Tendsto (fun k ↦ a k - 1) atTop (𝓝 0) := by
    simpa only [a, div_mul_cancel₀ _ (hv _).ne', mul_zero] using
      hd.mul (ht.rpow_const_nhds_zero he)
  have hne (k : ℕ) : a k - 1 ≠ 0 :=
    sub_ne_zero.mpr ((div_lt_one (hs k)).mpr (hm (Nat.lt_succ_self k))).ne
  have hvary : Tendsto (fun k ↦ a k - 1) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd', Eventually.of_forall hne⟩
  have hder := Real.hasDerivAt_rpow_const (x := 1) (p := -(1 + β)) (Or.inl one_ne_zero)
  have hpow : Tendsto (fun k ↦ (a k - 1)⁻¹ * (a k ^ (-(1 + β)) - 1)) atTop
      (𝓝 (-(1 + β))) := by
    simpa only [Function.comp_def, smul_eq_mul, add_sub_cancel, Real.one_rpow, mul_one]
      using hder.tendsto_slope_zero.comp hvary
  have hprod := hpow.mul hd
  rw [neg_mul_neg] at hprod
  apply hprod.congr'
  filter_upwards with k
  have ha := hne k
  have hcancel : (a k - 1)⁻¹ * (a k ^ (-(1 + β)) - 1) *
      ((a k - 1) / s k ^ (1 + β)) = (a k ^ (-(1 + β)) - 1) / s k ^ (1 + β) := by
    rw [← mul_div_assoc, mul_right_comm, inv_mul_cancel₀ ha, one_mul]
  apply hcancel.trans
  rw [Real.rpow_neg (div_pos (hs (k + 1)) (hs k)).le, Real.div_rpow (hs (k + 1)).le (hs k).le,
    inv_div, clock, clock]
  field_simp [(hv k).ne', (hv (k + 1)).ne']

/-- Helper for lem:fixed-continuation. Cesàro summation of the clock
increments gives the limiting product of cycle index and amplitude. -/
private theorem indexAmplitudeLimit {s : ℕ → ℝ} {β L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun j ↦ clock β (s (j + 1)) - clock β (s j)) atTop (𝓝 L)) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) * s j ^ (1 + β)) atTop (𝓝 L⁻¹) := by
  have hmean := h.cesaro
  simp only [Finset.sum_range_sub (fun j ↦ clock β (s j)), mul_sub] at hmean
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const (clock β (s 0))
  have hlinear : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹ * clock β (s j)) atTop (𝓝 L) := by
    simpa only [Pi.inv_apply, sub_add_cancel, zero_mul, add_zero] using hmean.add hz
  simpa only [clock, mul_inv, inv_inv] using hlinear.inv₀ hL.ne'

/-- Helper for lem:fixed-continuation. The reciprocal amplitude has the
exact asymptotic slope in eq:scale-asymptotics, and the rescaled amplitudes
converge to the reciprocal of that slope. -/
theorem scaleAsymptotics {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    let D := p.drift p.center / p.γ
    ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      let s := fun j ↦ (p.orbit β τ j).1
      Tendsto (fun j ↦ (s (j + 1) / s j - 1) / s j ^ (1 + β)) atTop (𝓝 (-D)) ∧
      Tendsto (fun j ↦ clock β (s (j + 1)) - clock β (s j)) atTop (𝓝 ((1 + β) * D)) ∧
      Tendsto (fun j : ℕ ↦ (j : ℝ) * s j ^ (1 + β)) atTop (𝓝 ((1 + β) * D)⁻¹) := by
  intro D
  obtain ⟨_, _, ε, hε, hexp⟩ := p.scaleExpansion hβ hβ'
  obtain ⟨_, _, _, _, _, _, δ, hδ, ht⟩ := p.existsTube hβ hβ'
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro τ hτ hs
  obtain ⟨hε', hδ'⟩ := lt_min_iff.mp hs
  have h := ht τ hτ hδ'
  have hd := scaleDefectLimit hβ' h.pos h.limit (hexp τ hτ hε')
  have hi := incrementLimit hβ h.pos h.limit h.decreasing hd
  have hD := mul_pos (add_pos zero_lt_one hβ) (div_pos p.drift_pos p.gamma_pos)
  exact ⟨hd, hi, indexAmplitudeLimit hD hi⟩

end Reference

/-- Helper for lem:fixed-continuation. At the numerical reference the
clock increments tend to one and the scale is asymptotic to `j^(-2/3)`,
including the unit leading constant. -/
theorem concreteScaleAsymptotics :
    ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      let s := fun j ↦ (concrete.orbit (1 / 2) τ j).1
      Tendsto (fun j ↦ Reference.clock (1 / 2) (s (j + 1)) - Reference.clock (1 / 2) (s j))
        atTop (𝓝 1) ∧
      Asymptotics.IsEquivalent atTop s (fun j : ℕ ↦ (j : ℝ) ^ (-(2 / 3 : ℝ))) := by
  have hβ : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have hβ' : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
  obtain ⟨ε, hε, ha⟩ := concrete.scaleAsymptotics hβ hβ'
  obtain ⟨_, _, _, _, _, _, δ, hδ, ht⟩ := concreteContinuation
  have hc : (1 + 1 / 2) * (concrete.drift concrete.center / concrete.γ) = 1 := by
    rw [concreteValues.2.2.1]
    norm_num [concrete]
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro τ hτ hs s
  obtain ⟨hε', hδ'⟩ := lt_min_iff.mp hs
  obtain ⟨_, hi, hlim⟩ := ha τ hτ hε'
  rw [hc] at hi hlim
  rw [inv_one] at hlim
  refine ⟨hi, Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have hp := hlim.rpow_const (p := 2 / 3) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  apply hp.congr'
  filter_upwards with j
  have hj := (ht τ hτ hδ').1.pos j
  have he : ((1 : ℝ) + 1 / 2) * (2 / 3) = 1 := by norm_num
  rw [Pi.div_apply, Real.rpow_neg (Nat.cast_nonneg _), div_inv_eq_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hj.le _), ← Real.rpow_mul hj.le,
    he, Real.rpow_one, mul_comm]

end DFPWolfe.AdaptivePolar
