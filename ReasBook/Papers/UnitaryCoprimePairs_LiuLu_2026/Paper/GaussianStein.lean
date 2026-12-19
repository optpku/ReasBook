/-
Authors: Yankun Wang
-/

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace Paper.GaussianStein

noncomputable def kernel (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

lemma kernel_pos (x : ℝ) : 0 < kernel x := Real.exp_pos _

lemma kernel_even (x : ℝ) : kernel (-x) = kernel x := by simp [kernel]

lemma kernel_deriv (x : ℝ) : HasDerivAt kernel (-x * kernel x) x := by
  have hd := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp
  convert! hd using 1 <;> simp [kernel, id] <;> ring

lemma kernel_continuous : Continuous kernel :=
  continuous_iff_continuousAt.mpr (fun x => (kernel_deriv x).continuousAt)

lemma integrable_kernel : Integrable kernel := by
  convert! integrable_exp_neg_mul_sq (by norm_num : 0 < (1 : ℝ)/2) using 1
  funext t
  unfold kernel
  congr 1
  ring

lemma integrable_abs_mul_kernel : Integrable (fun t : ℝ => |t| * kernel t) := by
  have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1 : ℝ)/2)).norm
  convert! hi using 1
  funext t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  unfold kernel
  congr 2
  ring

lemma abs_lipschitz_sub {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (x y : ℝ) :
    |g x - g y| ≤ |x-y| := by
  simpa [Real.dist_eq] using hg.dist_le_mul x y

lemma abs_lipschitz_le {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (x : ℝ) :
    |g x| ≤ |x| + |g 0| := by
  calc
    |g x| = |(g x - g 0) + g 0| := by rw [sub_add_cancel]
    _ ≤ |g x - g 0| + |g 0| := abs_add_le _ _
    _ ≤ _ := by
      have h := abs_lipschitz_sub hg x 0
      rw [sub_zero] at h
      linarith

lemma integrable_mul_kernel {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    Integrable (fun x => g x * kernel x) := by
  apply (integrable_abs_mul_kernel.add (integrable_kernel.const_mul |g 0|)).mono'
    (hg.continuous.mul kernel_continuous).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos x)]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_lipschitz_le hg x) (kernel_pos x).le

noncomputable def normalizer : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

lemma normalizer_pos : 0 < normalizer := by
  unfold normalizer
  positivity

lemma standard_pdf_eq (x : ℝ) : gaussianPDFReal 0 1 x = normalizer * kernel x := by
  simp [gaussianPDFReal_def, normalizer, kernel]

lemma normal_integral_eq (g : ℝ → ℝ) :
    (∫ t, g t ∂gaussianReal 0 1) = normalizer * (∫ t, g t * kernel t) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [standard_pdf_eq, smul_eq_mul]
  ring

lemma integrable_normal {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    Integrable g (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : NNReal) ≠ 0)]
  apply (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
    (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mpr
  have hi := (integrable_mul_kernel hg).const_mul normalizer
  convert! hi using 1
  funext t
  rw [toReal_gaussianPDF, standard_pdf_eq, smul_eq_mul]
  ring

lemma centered_integral_zero {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    (∫ t, (h t - ∫ x, h x ∂gaussianReal 0 1) * kernel t) = 0 := by
  let c := ∫ x, h x ∂gaussianReal 0 1
  have hn : normalizer * (∫ t, kernel t) = 1 := by
    have he := normal_integral_eq (fun _ => 1)
    simpa only [integral_const, probReal_univ, one_smul, one_mul] using he.symm
  have he : c = normalizer * (∫ t, h t * kernel t) := normal_integral_eq h
  change (∫ t, (h t - c) * kernel t) = 0
  simp_rw [sub_mul]
  rw [integral_sub (integrable_mul_kernel hh) (integrable_kernel.const_mul c), integral_const_mul]
  apply (mul_right_inj' normalizer_pos.ne').mp
  rw [mul_zero, mul_sub, ← he]
  calc
    c - normalizer * (c * ∫ t, kernel t) = c - c * (normalizer * ∫ t, kernel t) := by ring
    _ = 0 := by rw [hn, mul_one, sub_self]

/-- The classical upper-tail solution of the Gaussian Stein equation. -/
noncomputable def solution (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(∫ t in Ioi x, g t * kernel t) / kernel x

lemma tail_deriv {f : ℝ → ℝ} (hi : Integrable f) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in Ioi y, f t) (-f x) x := by
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (hi.intervalIntegrable (a := 0) (b := x))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he (y : ℝ) : (∫ t in Ioi y, f t) =
      (∫ t in Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..y, f t := by
    rw [← intervalIntegral.integral_interval_add_Ioi (a := (0 : ℝ)) (b := y)
      hi.integrableOn hi.integrableOn]
    ring
  convert! hFTC.const_sub (∫ t in Ioi (0 : ℝ), f t) using 1
  funext y
  exact he y

lemma solution_deriv {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (x : ℝ) :
    HasDerivAt (solution g) (x * solution g x + g x) x := by
  have hc : Continuous (fun t => g t * kernel t) :=
    hg.continuous.mul kernel_continuous
  have hi := tail_deriv (integrable_mul_kernel hg) hc x
  have hd := hi.neg.div (kernel_deriv x) (kernel_pos x).ne'
  convert! hd using 1
  simp only [solution, Pi.neg_apply]
  field_simp [(kernel_pos x).ne']
  ring

/-- Reflection converts the upper-tail estimate on nonnegative arguments to the
lower-tail estimate. Centering is exactly what cancels the total integral. -/
lemma solution_reflect {g : ℝ → ℝ} (hg : LipschitzWith 1 g)
    (hzero : (∫ t, g t * kernel t) = 0) (x : ℝ) :
    solution (fun t => g (-t)) x = -solution g (-x) := by
  have hswap : (∫ t in Ioi x, g (-t) * kernel t) = ∫ t in Iic (-x), g t * kernel t := by
    simpa only [kernel_even] using integral_comp_neg_Ioi x (fun t => g t * kernel t)
  have hi := integrable_mul_kernel hg
  have he := intervalIntegral.integral_Iic_add_Ioi (b := -x) hi.integrableOn hi.integrableOn
  rw [hzero] at he
  unfold solution
  rw [hswap, kernel_even, eq_neg_of_add_eq_zero_left he]
  ring

end Paper.GaussianStein
