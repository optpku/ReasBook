/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.GaussianStein
import Mathlib.Analysis.Calculus.MeanValue

/-! Universal Stein factors for Lipschitz tests. The constants are deliberately
coarse, since the main statements quantify over the rate constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace Paper.GaussianStein

private theorem integrable_pow_kernel (n : ℕ) :
    Integrable (fun t : ℝ => t^n * kernel t) := by
  convert! integrable_rpow_mul_exp_neg_mul_sq (b := (1:ℝ)/2)
    (s := (n:ℝ)) (by norm_num)
    (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg n)) using 1
  funext t
  rw [Real.rpow_natCast, kernel, show -(t^2)/2 = -(1/2:ℝ)*t^2 by ring]

private theorem pow_kernel_tendsto (n : ℕ) :
    Tendsto (fun t : ℝ => t^n * kernel t) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact mul_nonneg (pow_nonneg ht _) (kernel_pos t).le
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ t-2)])

noncomputable def tailMoment (n : ℕ) (x : ℝ) : ℝ := ∫ t in Ioi x, t^n * kernel t

lemma tailMoment_one (x : ℝ) : tailMoment 1 x = kernel x := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t => -kernel t) (f' := fun t => t^1 * kernel t) (a := x)
    (fun t _ => by simpa using! (kernel_deriv t).neg)
    (integrable_pow_kernel 1).integrableOn
    (by simpa using (pow_kernel_tendsto 0).neg)
  simpa [tailMoment] using h

lemma tailMoment_recurrence (n : ℕ) (x : ℝ) :
    tailMoment (n+2) x = x^(n+1) * kernel x + ((n:ℝ)+1) * tailMoment n x := by
  have hd (t : ℝ) : HasDerivAt (fun t => t^(n+1) * kernel t)
      (((n:ℝ)+1)*(t^n * kernel t) - t^(n+2)*kernel t) t := by
    have h := ((hasDerivAt_id t).pow (n+1)).mul (kernel_deriv t)
    convert! h using 1
    simp only [Pi.pow_apply, id, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [show n+2=(n+1)+1 by omega, pow_succ]
    ring
  have hi := ((integrable_pow_kernel n).const_mul ((n:ℝ)+1)).sub (integrable_pow_kernel (n+2))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x) (fun t _ => hd t)
    hi.integrableOn (pow_kernel_tendsto (n+1))
  rw [integral_sub ((integrable_pow_kernel n).const_mul ((n:ℝ)+1)).integrableOn
    (integrable_pow_kernel (n+2)).integrableOn, integral_const_mul] at h
  unfold tailMoment
  linarith

private noncomputable def A (x : ℝ) : ℝ := tailMoment 0 x / kernel x
private noncomputable def B (x : ℝ) : ℝ := (tailMoment 1 x - x * tailMoment 0 x) / kernel x
private noncomputable def C (x : ℝ) : ℝ :=
  (tailMoment 2 x - (2*x)*tailMoment 1 x + x^2 * tailMoment 0 x) / kernel x

private theorem B_eq (x : ℝ) : B x = (∫ t in Ioi x, (t-x)*kernel t) / kernel x := by
  have h1 : IntegrableOn (fun t => t*kernel t) (Ioi x) := by
    simpa only [pow_one] using (integrable_pow_kernel 1).integrableOn (s := Ioi x)
  have h0 := (integrable_kernel.const_mul x).integrableOn (s := Ioi x)
  simp only [B, tailMoment, pow_zero, pow_one, one_mul, sub_mul]
  rw [integral_sub h1 h0, integral_const_mul]

private theorem C_eq (x : ℝ) : C x = (∫ t in Ioi x, (t-x)^2*kernel t) / kernel x := by
  have he (t : ℝ) : (t-x)^2*kernel t =
      (t^2*kernel t - (2*x)*(t*kernel t)) + x^2*kernel t := by ring
  have h2 := (integrable_pow_kernel 2).integrableOn (s := Ioi x)
  have h1 : IntegrableOn (fun t => (2*x)*(t*kernel t)) (Ioi x) := by
    simpa using ((integrable_pow_kernel 1).const_mul (2*x)).integrableOn (s := Ioi x)
  have h0 := (integrable_kernel.const_mul (x^2)).integrableOn (s := Ioi x)
  have hAdd := integral_add (h2.sub h1) h0
  simp only [Pi.sub_apply] at hAdd
  simp only [C, tailMoment, he, pow_one, pow_zero, one_mul]
  rw [hAdd, integral_sub h2 h1, integral_const_mul, integral_const_mul]

private theorem A_nonneg (x : ℝ) : 0 ≤ A x := by
  unfold A tailMoment
  exact div_nonneg (integral_nonneg fun t => by simp [(kernel_pos t).le]) (kernel_pos x).le

private theorem B_nonneg (x : ℝ) : 0 ≤ B x := by
  rw [B_eq]
  apply div_nonneg _ (kernel_pos x).le
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := x))] with t ht
  exact mul_nonneg (sub_nonneg.mpr ht.le) (kernel_pos t).le

private theorem C_nonneg (x : ℝ) : 0 ≤ C x := by
  rw [C_eq]
  exact div_nonneg (integral_nonneg fun t => mul_nonneg (sq_nonneg _) (kernel_pos t).le)
    (kernel_pos x).le

private theorem xA_add_B (x : ℝ) : x*A x + B x = 1 := by
  unfold A B
  rw [tailMoment_one]
  field_simp [(kernel_pos x).ne']
  ring

private theorem xB_add_C (x : ℝ) : x*B x + C x = A x := by
  unfold A B C
  rw [show (2:ℕ) = 0+2 by decide, tailMoment_recurrence, tailMoment_one]
  simp only [Nat.cast_zero, zero_add, pow_one, one_mul]
  field_simp [(kernel_pos x).ne']
  ring

private theorem xC_le_two_B (x : ℝ) : x*C x ≤ 2*B x := by
  let H := ∫ t in Ioi x, (t-x)^3*kernel t
  have hH : 0 ≤ H := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := x))] with t ht
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.le) _) (kernel_pos t).le
  have h3 := (integrable_pow_kernel 3).integrableOn (s := Ioi x)
  have h2 := ((integrable_pow_kernel 2).const_mul (3*x)).integrableOn (s := Ioi x)
  have h1 := ((integrable_pow_kernel 1).const_mul (3*x^2)).integrableOn (s := Ioi x)
  have h0 := (integrable_kernel.const_mul (x^3)).integrableOn (s := Ioi x)
  have he (t : ℝ) : (t-x)^3*kernel t =
      t^3*kernel t - (3*x)*(t^2*kernel t) + (3*x^2)*(t^1*kernel t) - x^3*kernel t := by ring
  have hExpand : H = tailMoment 3 x - (3*x)*tailMoment 2 x +
      (3*x^2)*tailMoment 1 x - x^3*tailMoment 0 x := by
    unfold H tailMoment
    simp_rw [he]
    have hs := integral_sub ((h3.sub h2).add h1) h0
    have ha := integral_add (h3.sub h2) h1
    simp only [Pi.add_apply, Pi.sub_apply] at hs ha
    rw [hs, ha, integral_sub h3 h2, integral_const_mul, integral_const_mul, integral_const_mul]
    simp
  have hEq : 2*B x - x*C x = H / kernel x := by
    rw [hExpand]
    unfold B C
    have h2 := tailMoment_recurrence 0 x
    have h3 := tailMoment_recurrence 1 x
    norm_num at h2 h3
    rw [h3, h2, tailMoment_one]
    field_simp [(kernel_pos x).ne']
    ring
  exact sub_nonneg.mp (hEq ▸ div_nonneg hH (kernel_pos x).le)

private noncomputable def smallTail : ℝ := Real.exp ((1:ℝ)/2) * tailMoment 0 0

private theorem A_le_smallTail {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : A x ≤ smallTail := by
  have hm : tailMoment 0 x ≤ tailMoment 0 0 := by
    simp only [tailMoment, pow_zero, one_mul]
    apply setIntegral_mono_set integrable_kernel.integrableOn
      (ae_of_all _ (fun t => (kernel_pos t).le))
    exact ae_of_all _ (fun _ ht => hx.trans_lt ht)
  have hk : (kernel x)⁻¹ ≤ Real.exp ((1:ℝ)/2) := by
    unfold kernel
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hn : 0 ≤ tailMoment 0 0 := by
    simp only [tailMoment, pow_zero, one_mul]
    exact integral_nonneg fun t => (kernel_pos t).le
  unfold A smallTail
  rw [div_eq_mul_inv, mul_comm (Real.exp _)]
  exact mul_le_mul hm hk (inv_nonneg.mpr (kernel_pos x).le) hn

private theorem tail_bounds {x : ℝ} (hx : 0 ≤ x) :
    B x ≤ 1 ∧ x * B x ≤ 1 ∧ x^2 * B x ≤ 1 ∧ C x ≤ max smallTail 2 := by
  have hb : B x ≤ 1 := by nlinarith [xA_add_B x, mul_nonneg hx (A_nonneg x)]
  have hxb : x*B x ≤ A x := by linarith [xB_add_C x, C_nonneg x]
  have hxA : x*A x ≤ 1 := by linarith [xA_add_B x, B_nonneg x]
  have hx2b : x^2*B x ≤ 1 := by
    calc
      x^2*B x = x*(x*B x) := by ring
      _ ≤ x*A x := mul_le_mul_of_nonneg_left hxb hx
      _ ≤ 1 := hxA
  by_cases hx1 : x ≤ 1
  · exact ⟨hb, (mul_le_of_le_one_left (B_nonneg x) hx1).trans hb, hx2b,
      (show C x ≤ A x by nlinarith [xB_add_C x, mul_nonneg hx (B_nonneg x)]).trans
        ((A_le_smallTail hx hx1).trans (le_max_left _ _))⟩
  · have hx1' : 1 ≤ x := (lt_of_not_ge hx1).le
    have hxb1 : x*B x ≤ x*(x*B x) := le_mul_of_one_le_left (mul_nonneg hx (B_nonneg x)) hx1'
    have hc1 : C x ≤ x*C x := le_mul_of_one_le_left (C_nonneg x) hx1'
    exact ⟨hb, hxb1.trans (by convert! hx2b using 1 <;> ring), hx2b,
      hc1.trans ((xC_le_two_B x).trans ((by linarith : 2*B x ≤ 2).trans (le_max_right _ _)))⟩

private noncomputable def remainder (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in Ioi x, (g t-g x)*kernel t) / kernel x

private theorem abs_remainder_le {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (x : ℝ) :
    |remainder g x| ≤ B x := by
  have hi : Integrable (fun t => (g t-g x)*kernel t) := by
    simpa only [sub_mul] using! (integrable_mul_kernel hg).sub (integrable_kernel.const_mul (g x))
  have hi' : Integrable (fun t => (t-x)*kernel t) := by
    simpa only [sub_mul, pow_one] using! (integrable_pow_kernel 1).sub (integrable_kernel.const_mul x)
  unfold remainder
  rw [B_eq, abs_div, abs_of_pos (kernel_pos x)]
  apply div_le_div_of_nonneg_right _ (kernel_pos x).le
  apply (abs_integral_le_integral_abs (f := fun t => (g t-g x)*kernel t)).trans
  apply integral_mono_ae hi.abs.integrableOn hi'.integrableOn
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := x))] with t ht
  rw [abs_mul, abs_of_pos (kernel_pos t)]
  exact mul_le_mul_of_nonneg_right ((abs_lipschitz_sub hg t x).trans_eq (abs_of_nonneg (sub_nonneg.mpr ht.le)))
    (kernel_pos t).le

private theorem solution_split {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (x : ℝ) :
    solution g x = -g x * A x - remainder g x := by
  unfold solution A remainder tailMoment
  simp_rw [sub_mul, pow_zero, one_mul]
  rw [integral_sub (integrable_mul_kernel hg).integrableOn (integrable_kernel.const_mul (g x)).integrableOn,
    integral_const_mul]
  ring

private theorem bounds_nonnegative {g : ℝ → ℝ} (hg : LipschitzWith 1 g)
    {K x : ℝ} (hK : 0 ≤ K) (hg0 : |g 0| ≤ K) (hx : 0 ≤ x) :
    |x * solution g x + g x| ≤ 2+K ∧
    |solution g x + x*(x * solution g x + g x)| ≤ 4 + max smallTail 2 * K := by
  have hG : |g x| ≤ x + K := (abs_lipschitz_le hg x).trans (by rw [abs_of_nonneg hx]; linarith)
  have ⟨hB,hxB,hx2B,hC⟩ := tail_bounds hx
  have hr := abs_remainder_le hg x
  have hderiv : x * solution g x + g x = B x*g x - x*remainder g x := by
    rw [solution_split hg x]
    linear_combination -(g x) * (xA_add_B x)
  have hprod : solution g x + x*(x * solution g x + g x) =
      -C x*g x - (1+x^2)*remainder g x := by
    rw [hderiv, solution_split hg x]
    linear_combination (g x) * (xB_add_C x)
  constructor
  · rw [hderiv]
    calc
      _ ≤ |B x*g x| + |x*remainder g x| := abs_sub _ _
      _ ≤ B x*(x+K) + x*B x := by
        simp only [abs_mul, abs_of_nonneg (B_nonneg x), abs_of_nonneg hx]
        exact add_le_add (mul_le_mul_of_nonneg_left hG (B_nonneg x))
          (mul_le_mul_of_nonneg_left hr hx)
      _ ≤ 2+K := by nlinarith [mul_le_mul_of_nonneg_left hB hK]
  · rw [hprod]
    calc
      _ ≤ |(-C x)*g x| + |(1+x^2)*remainder g x| := abs_sub _ _
      _ ≤ C x*(x+K) + (1+x^2)*B x := by
        simp only [abs_mul, abs_neg, abs_of_nonneg (C_nonneg x), abs_of_nonneg (by positivity : 0 ≤ 1+x^2)]
        exact add_le_add (mul_le_mul_of_nonneg_left hG (C_nonneg x))
          (mul_le_mul_of_nonneg_left hr (by positivity))
      _ ≤ 4+max smallTail 2*K := by
        nlinarith [xC_le_two_B x, mul_le_mul_of_nonneg_right hC hK]

private theorem solution_bounds {g : ℝ → ℝ} (hg : LipschitzWith 1 g)
    (hzero : (∫ t, g t * kernel t) = 0) {K : ℝ} (hK : 0 ≤ K) (hg0 : |g 0| ≤ K) (x : ℝ) :
    |x * solution g x + g x| ≤ 2+K ∧
    |solution g x + x*(x * solution g x + g x)| ≤ 4 + max smallTail 2 * K := by
  by_cases hx : 0 ≤ x
  · exact bounds_nonnegative hg hK hg0 hx
  · have hr : LipschitzWith 1 (fun t => g (-t)) := by
      refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
      simpa [Real.dist_eq, show -u - -v = -(u-v) by ring] using hg.dist_le_mul (-u) (-v)
    have hh := bounds_nonnegative hr hK (by simpa using hg0) (by linarith : 0 ≤ -x)
    rw [solution_reflect hg hzero, neg_neg] at hh
    constructor
    · simpa only [neg_mul_neg] using hh.1
    · have he : -solution g x + -x*(-x * -solution g x + g x) =
          -(solution g x + x*(x*solution g x + g x)) := by ring
      simpa only [he, abs_neg] using hh.2

/-- Uniform bounds for solutions of the Gaussian Stein equation for all real
one-Lipschitz tests. The analytic estimates use three Gaussian tail moments. -/
theorem exists_stein_factors : ∃ M : ℝ, 0 ≤ M ∧ ∃ L : NNReal,
    ∀ h : ℝ → ℝ, LipschitzWith 1 h → ∃ f f' : ℝ → ℝ,
      (∀ x, HasDerivAt f (f' x) x) ∧ (∀ x, |f' x| ≤ M) ∧ LipschitzWith L f' ∧
      ∀ x, f' x - x*f x = h x - ∫ t, h t ∂gaussianReal 0 1 := by
  let K := ∫ t, |t| ∂gaussianReal 0 1
  have hK : 0 ≤ K := integral_nonneg (fun t => abs_nonneg t)
  let C₀ : NNReal := ⟨4+max smallTail 2*K, by positivity⟩
  refine ⟨2+K, by linarith, C₀+1, ?_⟩
  intro h hh
  let g (x : ℝ) := h x - ∫ t, h t ∂gaussianReal 0 1
  have hg : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    simpa [g, Real.dist_eq] using hh.dist_le_mul x y
  have hg0 : |g 0| ≤ K := by
    have hi := integrable_normal hh
    have h1 : g 0 = ∫ t, h 0 - h t ∂gaussianReal 0 1 := by
      unfold g
      rw [integral_sub (integrable_const _) hi]
      simp
    rw [h1]
    apply (abs_integral_le_integral_abs (f := fun t => h 0 - h t)).trans
    have hID : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
    apply integral_mono (((integrable_const _).sub hi).abs) (integrable_normal hID).abs
    intro t
    simpa using abs_lipschitz_sub hh 0 t
  have hzero : (∫ t, g t * kernel t) = 0 := centered_integral_zero hh
  let f := solution g
  let f' (x : ℝ) := x*f x + g x
  have hd (x : ℝ) : HasDerivAt f (f' x) x := solution_deriv hg x
  have hs (x : ℝ) := solution_bounds hg hzero hK hg0 x
  have hdProd (x : ℝ) : HasDerivAt (fun y => y*f y) (f x + x*f' x) x := by
    simpa [id, add_comm] using! (hasDerivAt_id x).mul (hd x)
  have hLipProd : LipschitzWith C₀ (fun x => x*f x) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hdProd x).differentiableAt)
    intro x
    rw [(hdProd x).deriv]
    change ‖f x + x*f' x‖ ≤ (C₀ : ℝ)
    exact (Real.norm_eq_abs _).symm ▸ (hs x).2
  exact ⟨f, f', hd, fun x => (hs x).1, hLipProd.add hg, fun x => by dsimp [f', g]; ring⟩

end Paper.GaussianStein
