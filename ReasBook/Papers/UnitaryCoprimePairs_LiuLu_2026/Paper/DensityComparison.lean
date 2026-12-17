/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Probability
import UnitaryCoprimePairs_LiuLu_2026.Ch2.SourceProbabilityMetricProofs
import UnitaryCoprimePairs_LiuLu_2026.Ch2.Proposition_2_3_3
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a Wasserstein test bound to CDFs by integrating a clipped
unit-slope ramp. Lebesgue domination controls each triangular remainder with
its exact area, so this argument retains the paper's constant sqrt(2 C b). -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Paper
namespace DensityComparison

noncomputable def ramp (x δ : ℝ) (y : ℝ) : ℝ := max 0 (min δ (x+δ-y))

noncomputable def step (x δ : ℝ) : ℝ → ℝ := (Iic x).indicator (fun _ => δ)

noncomputable def triangleDown (a b : ℝ) : ℝ → ℝ :=
  (Ioc a b).indicator (fun y => b-y)

noncomputable def triangleUp (a b : ℝ) : ℝ → ℝ :=
  (Ioc a b).indicator (fun y => y-a)

theorem ramp_lipschitz (x δ : ℝ) : LipschitzWith 1 (ramp x δ) := by
  have h : LipschitzWith 1 (fun y : ℝ => x+δ-y) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul,
      show x+δ-a-(x+δ-b) = -(a-b) by ring, abs_neg] using
      (le_rfl : |a-b| ≤ |a-b|)
  exact (h.const_min δ).const_max 0

private theorem triangleDown_nonneg (a b y : ℝ) : 0 ≤ triangleDown a b y := by
  by_cases h : y ∈ Ioc a b
  · rw [triangleDown, indicator_of_mem h]
    exact sub_nonneg.mpr h.2
  · simp [triangleDown, h]

private theorem triangleUp_nonneg (a b y : ℝ) : 0 ≤ triangleUp a b y := by
  by_cases h : y ∈ Ioc a b
  · rw [triangleUp, indicator_of_mem h]
    exact sub_nonneg.mpr h.1.le
  · simp [triangleUp, h]

theorem ramp_eq_step_add_triangle (x δ y : ℝ) (hδ : 0 ≤ δ) :
    ramp x δ y = step x δ y + triangleDown x (x+δ) y := by
  by_cases h : y ≤ x
  · have hmin : δ ≤ x+δ-y := by linarith
    simp [ramp, step, triangleDown, Set.indicator, h, not_lt_of_ge h,
      min_eq_left hmin, max_eq_right hδ]
  · have hx : x < y := lt_of_not_ge h
    by_cases hy : y ≤ x+δ
    · have hmin : x+δ-y ≤ δ := by linarith
      simp [ramp, step, triangleDown, Set.indicator, h, hx, hy,
        min_eq_right hmin]
    · have hz : min δ (x+δ-y) ≤ 0 :=
        (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_ge hy))
      simp [ramp, step, triangleDown, Set.indicator, h, hy, max_eq_left hz]

theorem ramp_add_triangle_eq_step (x δ y : ℝ) (hδ : 0 ≤ δ) :
    ramp (x-δ) δ y + triangleUp (x-δ) x y = step x δ y := by
  have h := ramp_eq_step_add_triangle (x-δ) δ y hδ
  rw [sub_add_cancel] at h
  rw [h]
  by_cases hleft : y ≤ x-δ
  · have hright : y ≤ x := hleft.trans (sub_le_self _ hδ)
    simp [step, triangleDown, triangleUp, Set.indicator, hleft, hright, not_lt_of_ge hleft]
  · by_cases hright : y ≤ x
    · simp [step, triangleDown, triangleUp, Set.indicator, hleft, hright, lt_of_not_ge hleft]
    · simp [step, triangleDown, triangleUp, Set.indicator, hleft, hright]

private theorem integrable_step (μ : ProbabilityMeasure ℝ) (x δ : ℝ) :
    Integrable (step x δ) (μ : Measure ℝ) :=
  (integrable_const δ).indicator measurableSet_Iic

private theorem integral_step (μ : ProbabilityMeasure ℝ) (x δ : ℝ) :
    (∫ y, step x δ y ∂(μ : Measure ℝ)) = δ * cdf μ x := by
  simpa only [step, cdf, smul_eq_mul, mul_comm] using
    (integral_indicator_const (μ := (μ : Measure ℝ)) δ (s := Iic x) measurableSet_Iic)

private theorem interval_integral_down (a b : ℝ) :
    (∫ y in a..b, b-y) = (b-a)^2/2 := by
  have hc : IntervalIntegrable (fun _ : ℝ => b) volume a b := intervalIntegrable_const
  have hi : IntervalIntegrable (fun y : ℝ => y) volume a b := continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub hc hi, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

private theorem interval_integral_up (a b : ℝ) :
    (∫ y in a..b, y-a) = (b-a)^2/2 := by
  have hc : IntervalIntegrable (fun _ : ℝ => a) volume a b := intervalIntegrable_const
  have hi : IntervalIntegrable (fun y : ℝ => y) volume a b := continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub hi hc, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- Integration of a nonnegative function on a bounded interval under
Lebesgue domination. This supplies both integrability and the upper bound. -/
private theorem dominated_indicator_integral {ν : Measure ℝ} {C a b : ℝ}
    (hC : 0 ≤ C) (hν : ν ≤ ENNReal.ofReal C • volume) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume a b)
    (hnonneg : ∀ y ∈ Ioc a b, 0 ≤ f y) :
    Integrable ((Ioc a b).indicator f) ν ∧
      (∫ y, (Ioc a b).indicator f y ∂ν) ≤ C * ∫ y in a..b, f y := by
  have hvol := hf.1.integrable_indicator measurableSet_Ioc
  have hscaled : Integrable ((Ioc a b).indicator f) (ENNReal.ofReal C • volume) :=
    hvol.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hscaled.mono_measure hν, ?_⟩
  have hge : ∀ y, 0 ≤ (Ioc a b).indicator f y := by
    intro y
    by_cases hy : y ∈ Ioc a b
    · rw [indicator_of_mem hy]
      exact hnonneg y hy
    · simp [hy]
  calc
    _ ≤ ∫ y, (Ioc a b).indicator f y ∂(ENNReal.ofReal C • volume) :=
      integral_mono_measure hν (ae_of_all _ hge) hscaled
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
        integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]

/-- The ramp estimate before optimizing its width. -/
theorem cdf_scaled_bound {μ ν : ProbabilityMeasure ℝ} {C b : ℝ}
    (hC : 0 ≤ C) (hν : (ν : Measure ℝ) ≤ ENNReal.ofReal C • volume)
    (hW : WassersteinMeasureBound (μ : Measure ℝ) (ν : Measure ℝ) b)
    (x δ : ℝ) (hδ : 0 < δ) :
    δ * |cdf μ x - cdf ν x| ≤ b + C*(δ^2/2) := by
  obtain ⟨hupμ,hupν,hup⟩ := hW (ramp x δ) (ramp_lipschitz x δ)
  obtain ⟨hdownμ,hdownν,hdown⟩ := hW (ramp (x-δ) δ) (ramp_lipschitz (x-δ) δ)
  obtain ⟨htriD,hboundD⟩ := dominated_indicator_integral hC hν
    (show x ≤ x+δ by linarith) (fun y => x+δ-y)
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)
    (fun _ hy => sub_nonneg.mpr hy.2)
  obtain ⟨htriU,hboundU⟩ := dominated_indicator_integral hC hν
    (show x-δ ≤ x by linarith) (fun y => y-(x-δ))
    ((continuous_id.sub continuous_const).intervalIntegrable _ _)
    (fun _ hy => sub_nonneg.mpr hy.1.le)
  change Integrable (triangleDown x (x+δ)) (ν : Measure ℝ) at htriD
  change Integrable (triangleUp (x-δ) x) (ν : Measure ℝ) at htriU
  rw [interval_integral_down, show x+δ-x = δ by ring] at hboundD
  rw [interval_integral_up, show x-(x-δ) = δ by ring] at hboundU
  change (∫ y, triangleDown x (x+δ) y ∂(ν : Measure ℝ)) ≤ C*(δ^2/2) at hboundD
  change (∫ y, triangleUp (x-δ) x y ∂(ν : Measure ℝ)) ≤ C*(δ^2/2) at hboundU
  have hμu : δ*cdf μ x ≤ ∫ y, ramp x δ y ∂(μ : Measure ℝ) := by
    rw [← integral_step μ x δ]
    apply integral_mono (integrable_step μ x δ) hupμ
    intro y
    rw [ramp_eq_step_add_triangle x δ y hδ.le]
    exact le_add_of_nonneg_right (triangleDown_nonneg x (x+δ) y)
  have hμl : (∫ y, ramp (x-δ) δ y ∂(μ : Measure ℝ)) ≤ δ*cdf μ x := by
    rw [← integral_step μ x δ]
    apply integral_mono hdownμ (integrable_step μ x δ)
    intro y
    rw [← ramp_add_triangle_eq_step x δ y hδ.le]
    exact le_add_of_nonneg_right (triangleUp_nonneg (x-δ) x y)
  have hνu : (∫ y, ramp x δ y ∂(ν : Measure ℝ)) =
      δ*cdf ν x + ∫ y, triangleDown x (x+δ) y ∂(ν : Measure ℝ) := by
    rw [← integral_step ν x δ, ← integral_add (integrable_step ν x δ) htriD]
    exact integral_congr_ae (ae_of_all _ (fun y => ramp_eq_step_add_triangle x δ y hδ.le))
  have hνl : (∫ y, ramp (x-δ) δ y ∂(ν : Measure ℝ)) +
      (∫ y, triangleUp (x-δ) x y ∂(ν : Measure ℝ)) = δ*cdf ν x := by
    rw [← integral_step ν x δ, ← integral_add hdownν htriU]
    exact integral_congr_ae (ae_of_all _ (fun y => ramp_add_triangle_eq_step x δ y hδ.le))
  calc
    δ * |cdf μ x-cdf ν x| = |δ*(cdf μ x-cdf ν x)| := by
      rw [abs_mul, abs_of_nonneg hδ.le]
    _ ≤ b+C*(δ^2/2) := by
      rw [mul_sub]
      refine abs_le.mpr ⟨?_,?_⟩
      · linarith only [hμl,hνl,hboundU,(abs_le.mp hdown).1]
      · linarith only [hμu,hνu,hboundD,(abs_le.mp hup).2]

/-- Pointwise CDF comparison with the exact sqrt(2 C b) constant. -/
theorem cdf_le_sqrt_of_test_bound {μ ν : ProbabilityMeasure ℝ} {C b : ℝ}
    (hC : 0 < C) (hν : (ν : Measure ℝ) ≤ ENNReal.ofReal C • volume)
    (hW : WassersteinMeasureBound (μ : Measure ℝ) (ν : Measure ℝ) b)
    (x : ℝ) : |cdf μ x-cdf ν x| ≤ Real.sqrt (2*C*b) := by
  let d := |cdf μ x-cdf ν x|
  change d ≤ _
  by_cases hd : d = 0
  · rw [hd]
    exact Real.sqrt_nonneg _
  have hdpos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (fun hz => hd hz.symm)
  let δ := d/C
  have hδ : 0 < δ := div_pos hdpos hC
  have hCδ : C*δ = d := by
    dsimp [δ]
    rw [mul_comm, div_mul_cancel₀ _ hC.ne']
  have h := cdf_scaled_bound (μ := μ) (ν := ν) hC.le hν hW x δ hδ
  change δ*d ≤ b+C*(δ^2/2) at h
  have hquad : C*(δ^2/2) = d*δ/2 := by rw [← mul_div_assoc, pow_two, ← mul_assoc, hCδ]
  rw [hquad, mul_comm d δ] at h
  have hlin : δ*d ≤ 2*b := by linarith only [h]
  apply Real.le_sqrt_of_sq_le
  calc
    d^2 = C*(δ*d) := by rw [← mul_assoc, hCδ, pow_two]
    _ ≤ C*(2*b) := mul_le_mul_of_nonneg_left hlin hC.le
    _ = 2*C*b := by ring

/-- A bound on every Lipschitz test bounds the actual project Wasserstein metric. -/
theorem wassersteinMetric_le_of_test_bound {μ ν : ProbabilityMeasure ℝ} {b : ℝ}
    (hW : WassersteinMeasureBound (μ : Measure ℝ) (ν : Measure ℝ) b) :
    ProbabilityMetric.wassersteinMetric μ ν ≤ b := by
  unfold ProbabilityMetric.wassersteinMetric ProbabilityMetric.probabilityMetric
  apply csSup_le
  · refine ⟨0, fun _ : ℝ => (0:ℝ), ?_, ?_⟩
    · exact (LipschitzWith.const (0:ℝ)).weaken (by norm_num)
    · simp [ProbabilityMetric.integralAsMeasure]
  · rintro r ⟨f,hf,rfl⟩
    exact (hW f hf).2.2

/-- The standard Gaussian density is bounded by 1. This coarse constant is
sufficient for the rate and keeps the normalization explicit. -/
theorem standardNormal_le_volume : (standardNormal : Measure ℝ) ≤ volume := by
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hd (x : ℝ) : gaussianPDF 0 1 x ≤ (1 : ENNReal) := by
    rw [gaussianPDF, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hs : (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hπ)
    have he : Real.exp (-x^2/2) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))
    exact mul_le_one₀ hs (Real.exp_pos _).le he
  change gaussianReal 0 1 ≤ volume
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : NNReal) ≠ 0)]
  have hdom := withDensity_mono (μ := (volume : Measure ℝ))
    (f := gaussianPDF 0 1) (g := fun _ => 1) (ae_of_all _ hd)
  simpa [withDensity_const] using hdom

private theorem sqrt_rate (B t : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    Real.sqrt (2 * (B * t^(-(1:ℝ)/2))) =
      Real.sqrt (2*B) * t^(-(1:ℝ)/4) := by
  rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2*B),
    Real.sqrt_eq_rpow (t^(-(1:ℝ)/2)), ← Real.rpow_mul ht]
  norm_num

/-- The actual standard-normal CDF rate from the Wasserstein test rate. -/
theorem normal_cdf_rate_of_test_bound {μ : ProbabilityMeasure ℝ} {B t : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t)
    (h : WassersteinMeasureBound (μ : Measure ℝ) (standardNormal : Measure ℝ)
      (B * t ^ (-(1 : ℝ) / 2))) (x : ℝ) :
    |cdf μ x-cdf standardNormal x| ≤ Real.sqrt (2*B) * t^(-(1:ℝ)/4) := by
  have hν : (standardNormal : Measure ℝ) ≤ ENNReal.ofReal 1 • volume := by
    simpa using standardNormal_le_volume
  have hb := cdf_le_sqrt_of_test_bound (μ := μ) (ν := standardNormal) zero_lt_one hν h x
  simpa only [mul_one, sqrt_rate B t hB ht] using hb

/-- An eventual CDF error bound with exponent -1/4 implies the stated limit. -/
theorem tendsto_of_quarter_rate (f : ℕ → ℝ) (a K : ℝ)
    (h : ∀ m ≥ 2, |f m - a| ≤ K * (m : ℝ) ^ (-(1 : ℝ) / 4)) :
    Tendsto f atTop (𝓝 a) := by
  have hr : Tendsto (fun m : ℕ => (m:ℝ)^(-(1:ℝ)/4)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/4 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hk : Tendsto (fun m : ℕ => K*(m:ℝ)^(-(1:ℝ)/4)) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using hr.const_mul K
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hk
  exact eventually_atTop.mpr ⟨2, fun m hm => by simpa only [Real.dist_eq] using h m hm⟩

/-- Full main theorem interface follows from its actual Wasserstein test rate.
The test rate supplies both the CDF rate and its limiting conclusion. -/
theorem mainTheorem_of_testRate (kind : PairKind)
    (h : ∀ l : ℕ, 0 < l → ∃ N : ℕ, 0 < N ∧ ∃ B : ℝ, 0 < B ∧
      ∀ m n : ℕ, 2 ≤ m → ∀ hn : 2 ≤ n, l ≤ n → N < n →
        WassersteinMeasureBound
          (normalizedLaw kind l m n (by omega) : Measure ℝ)
          (standardNormal : Measure ℝ) (B*(m:ℝ)^(-(1:ℝ)/2))) :
    MainTheoremStatement kind := by
  intro l hl
  obtain ⟨N,hN,B,hB,hRate⟩ := h l hl
  let K := Real.sqrt (2*B)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  refine ⟨N,hN,B,K,hB,hK,?_,?_⟩
  · intro m n hm hn hln hNn
    have hw := hRate m n hm hn hln hNn
    exact ⟨wassersteinMetric_le_of_test_bound hw,
      normal_cdf_rate_of_test_bound hB.le (Nat.cast_nonneg m) hw⟩
  · intro n hn hln hNn x
    apply tendsto_of_quarter_rate (K := K)
    intro m hm
    exact normal_cdf_rate_of_test_bound hB.le (Nat.cast_nonneg m)
      (hRate m n hm hn hln hNn) x

/-- A Lipschitz test centered at zero is dominated by the absolute coordinate.
This supplies the integrability and the finite bound needed for the actual sSup. -/
private theorem anchored_test_bound (ρ : ProbabilityMeasure ℝ)
    (hρ : Integrable (fun x : ℝ => x) (ρ : Measure ℝ))
    (f : ℝ → ℝ) (hf : LipschitzWith 1 f) :
    Integrable f (ρ : Measure ℝ) ∧
      |(∫ y, f y ∂(ρ : Measure ℝ)) - f 0| ≤ ∫ y, |y| ∂(ρ : Measure ℝ) := by
  have hpt (y : ℝ) : |f y-f 0| ≤ |y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, sub_zero] using hf.dist_le_mul y 0
  have habs : Integrable (fun y : ℝ => |y|) (ρ : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hρ.norm
  have hc : Continuous (fun y => f y-f 0) := hf.continuous.sub continuous_const
  have hanchor : Integrable (fun y => f y-f 0) (ρ : Measure ℝ) :=
    habs.mono' hc.aestronglyMeasurable (ae_of_all _ (fun y => by
      simpa only [Real.norm_eq_abs] using hpt y))
  have hfρ : Integrable f (ρ : Measure ℝ) := by
    have heq : (fun y => f y-f 0+f 0) = f := funext (fun y => sub_add_cancel _ _)
    rw [← heq]
    exact hanchor.add (integrable_const (f 0))
  have hshift : (∫ y, f y-f 0 ∂(ρ : Measure ℝ)) =
      (∫ y, f y ∂(ρ : Measure ℝ)) - f 0 := by
    rw [integral_sub hfρ (integrable_const (f 0))]
    simp
  refine ⟨hfρ,?_⟩
  rw [← hshift]
  calc
    _ ≤ ∫ y, |f y-f 0| ∂(ρ : Measure ℝ) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := (ρ : Measure ℝ)) (fun y => f y-f 0)
    _ ≤ _ := by
      have hi : Integrable (fun y => |f y-f 0|) (ρ : Measure ℝ) := by
        simpa only [Real.norm_eq_abs] using hanchor.norm
      exact integral_mono hi habs hpt

private theorem two_law_test_bound (μ ν : ProbabilityMeasure ℝ)
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (f : ℝ → ℝ) (hf : LipschitzWith 1 f) :
    Integrable f (μ : Measure ℝ) ∧ Integrable f (ν : Measure ℝ) ∧
      |ProbabilityMetric.integralAsMeasure μ f - ProbabilityMetric.integralAsMeasure ν f|
        ≤ (∫ y, |y| ∂(μ : Measure ℝ)) + (∫ y, |y| ∂(ν : Measure ℝ)) := by
  obtain ⟨hiμ,hbμ⟩ := anchored_test_bound μ hμ f hf
  obtain ⟨hiν,hbν⟩ := anchored_test_bound ν hν f hf
  refine ⟨hiμ,hiν,?_⟩
  unfold ProbabilityMetric.integralAsMeasure
  let A := ∫ y, f y ∂(μ : Measure ℝ)
  let B := ∫ y, f y ∂(ν : Measure ℝ)
  change |A-B| ≤ _
  calc
    |A-B| ≤ |A-f 0|+|f 0-B| := abs_sub_le A (f 0) B
    _ = |A-f 0|+|B-f 0| := by rw [abs_sub_comm (f 0) B]
    _ ≤ _ := add_le_add hbμ hbν

/-- On the finite-first-moment domain, the actual Wasserstein sSup bounds
every integrable one-Lipschitz test. -/
theorem test_bound_of_firstMoments (μ ν : ProbabilityMeasure ℝ)
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) :
    WassersteinMeasureBound (μ : Measure ℝ) (ν : Measure ℝ)
      (ProbabilityMetric.wassersteinMetric μ ν) := by
  have hbdd : BddAbove (ProbabilityMetric.integralDifferenceSet
      ProbabilityMetric.wassersteinTestFamily μ ν) := by
    refine ⟨(∫ y, |y| ∂(μ : Measure ℝ))+(∫ y, |y| ∂(ν : Measure ℝ)),?_⟩
    rintro r ⟨f,hf,rfl⟩
    exact (two_law_test_bound μ ν hμ hν f hf).2.2
  intro f hf
  obtain ⟨hiμ,hiν,_⟩ := two_law_test_bound μ ν hμ hν f hf
  exact ⟨hiμ,hiν,ProbabilityMetric.le_probabilityMetric _ μ ν hbdd f hf⟩

/-- Exact proof of the current source Proposition4.1 interface, on its
explicit finite-first-moment Wasserstein domain. -/
theorem source_density_comparison : ProbabilityMetric.DensityComparisonStatement := by
  intro C hC μ ν density _ hν hbd hμi hνi
  have hdom : (ν : Measure ℝ) ≤ ENNReal.ofReal C • volume := by
    rw [hν, ← withDensity_const]
    exact withDensity_mono hbd
  have htest := test_bound_of_firstMoments μ ν hμi hνi
  rw [ProbabilityMetric.source_kolmogorovCDFStatement μ ν]
  apply csSup_le (Set.range_nonempty _)
  rintro r ⟨x,rfl⟩
  exact cdf_le_sqrt_of_test_bound (μ := μ) (ν := ν) hC hdom htest x

end DensityComparison
end Paper
