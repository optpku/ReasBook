/-
Authors: Yankun Wang
-/

import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Finite local dependence expansion for the normal Stein operator.
The variance of the neighborhood product sum is an explicit premise of the
last estimate. Independence of a single variable from its outside block is
used only for the leave-neighborhood cancellation. -/

open MeasureTheory ProbabilityTheory Finset

namespace Paper.FiniteStein

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Integrability on a finite probability space, including all product terms. -/
theorem integrable_finite (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    Integrable f μ := by
  simpa only [integrableOn_univ] using
    (IntegrableOn.of_finite (μ := μ) (f := f) (Set.finite_univ : (Set.univ : Set Ω).Finite))

/-- A first-order Taylor estimate using only Lipschitz continuity of the derivative. -/
theorem abs_taylor_le {f f' : ℝ → ℝ} {L : NNReal}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hL : LipschitzWith L f') (a b : ℝ) :
    |f b - f a - f' a * (b - a)| ≤ (L : ℝ) * |b - a| ^ 2 := by
  let g (t : ℝ) := f (a + t * (b - a)) - t * ((b - a) * f' a)
  let g' (t : ℝ) := (f' (a + t * (b - a)) - f' a) * (b - a)
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    have harg := ((hasDerivAt_id t).mul_const (b - a)).const_add a
    have hs := ((hd (a + t * (b - a))).comp t harg).sub
      ((hasDerivAt_id t).mul_const ((b - a) * f' a))
    convert! hs using 1 <;> simp [g, g', Function.comp_def, id] <;> ring
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖g' t‖ ≤ (L : ℝ) * |b - a| ^ 2 := by
    have h := hL.dist_le_mul (a + t * (b - a)) a
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] at h
    simp only [g', Real.norm_eq_abs, abs_mul, pow_two]
    calc
      _ ≤ ((L : ℝ) * (t * |b - a|)) * |b - a| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = t * ((L : ℝ) * (|b - a| * |b - a|)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ht.2.le
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt) hb
  have he : g 1 - g 0 = f b - f a - f' a * (b - a) := by
    simp only [g, one_mul, zero_mul, add_zero, sub_zero]
    ring
  simpa only [he, Real.norm_eq_abs] using h

/-- The first absolute moment is bounded by the square root of the second moment. -/
theorem integral_abs_le_sqrt (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ) :
    (∫ x, |g x| ∂μ) ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  let a := ∫ x, |g x| ∂μ
  have hnonneg : 0 ≤ (∫ x, (|g x| - a)^2 ∂μ) :=
    integral_nonneg (fun x => sq_nonneg _)
  have heq : (∫ x, (|g x| - a)^2 ∂μ) = (∫ x, g x ^ 2 ∂μ) - a^2 := by
    calc
      _ = ∫ x, (g x ^ 2 - |g x| * (2*a)) + a^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [sub_sq, sq_abs]
        ring
      _ = _ := by
        rw [integral_add (integrable_finite μ _) (integrable_finite μ _),
          integral_sub (integrable_finite μ _) (integrable_finite μ _), integral_mul_const]
        simp only [integral_const, probReal_univ, one_smul]
        change (∫ x, g x ^ 2 ∂μ) - a * (2*a) + a^2 = _
        ring
  exact Real.le_sqrt_of_sq_le (by linarith)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def total (Y : ι → Ω → ℝ) (x : Ω) : ℝ := ∑ i, Y i x

noncomputable def neighborhoodSum (Y : ι → Ω → ℝ) (N : ι → Finset ι) (i : ι) (x : Ω) : ℝ :=
  ∑ j ∈ N i, Y j x

noncomputable def outsideSum (Y : ι → Ω → ℝ) (N : ι → Finset ι) (i : ι) (x : Ω) : ℝ :=
  ∑ j ∈ (N i)ᶜ, Y j x

noncomputable def quadraticSum (Y : ι → Ω → ℝ) (N : ι → Finset ι) (x : Ω) : ℝ :=
  ∑ i, Y i x * neighborhoodSum Y N i x

theorem total_sub_outside (Y : ι → Ω → ℝ) (N : ι → Finset ι) (i : ι) (x : Ω) :
    total Y x - outsideSum Y N i x = neighborhoodSum Y N i x := by
  unfold total outsideSum neighborhoodSum
  rw [← Finset.sum_add_sum_compl (N i)]
  ring

/-- The term involving the outside sum vanishes by independence and centering. -/
theorem cancel_outside (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ι → Ω → ℝ) (N : ι → Finset ι) (i : ι) {f : ℝ → ℝ}
    (hf : Measurable f) (hmean : (∫ x, Y i x ∂μ) = 0)
    (hind : IndepFun (Y i) (outsideSum Y N i) μ) :
    (∫ x, Y i x * f (outsideSum Y N i x) ∂μ) = 0 := by
  have h := (hind.comp measurable_id hf).integral_fun_mul_eq_mul_integral
    (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
  simpa only [Function.comp_apply, id_eq, hmean, zero_mul] using h

/-- The first term in the local dependence expansion. The second uses a separate
bound on fluctuations of the neighborhood product sum. -/
theorem residual_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ι → Ω → ℝ) (N : ι → Finset ι) (D : ℕ) {b M : ℝ} {L : NNReal}
    (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hY : ∀ i x, |Y i x| ≤ b) (hD : ∀ i, (N i).card ≤ D)
    (hmean : ∀ i, (∫ x, Y i x ∂μ) = 0)
    (hind : ∀ i, IndepFun (Y i) (outsideSum Y N i) μ)
    {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hL : LipschitzWith L f') (hf' : ∀ x, |f' x| ≤ M) :
    |∫ x, f' (total Y x) - total Y x * f (total Y x) ∂μ| ≤
      (L : ℝ) * (Fintype.card ι : ℝ) * (D : ℝ)^2 * b^3 +
        M * Real.sqrt (∫ x, (1 - quadraticSum Y N x)^2 ∂μ) := by
  let W := total Y
  let Q := quadraticSum Y N
  let err (i : ι) (x : Ω) := Y i x *
    (f (outsideSum Y N i x) - f (W x) + f' (W x) * neighborhoodSum Y N i x)
  let errSum (x : Ω) := ∑ i, err i x
  have hcont : Continuous f :=
    (show Differentiable ℝ f from fun x => (hd x).differentiableAt).continuous
  have hcancel (i : ι) := cancel_outside μ Y N i hcont.measurable (hmean i) (hind i)
  have heq (x : Ω) : f' (W x) - W x * f (W x) =
      f' (W x) * (1 - Q x) + errSum x - ∑ i, Y i x * f (outsideSum Y N i x) := by
    have hterm (i : ι) : err i x = Y i x * f (outsideSum Y N i x) -
        Y i x * f (W x) + f' (W x) * (Y i x * neighborhoodSum Y N i x) := by
      dsimp [err]
      ring
    have hs : errSum x = (∑ i, Y i x * f (outsideSum Y N i x)) -
        W x * f (W x) + f' (W x) * Q x := by
      simp only [errSum, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_mul, Finset.mul_sum, W, total, Q, quadraticSum]
    rw [hs]
    ring
  have hzero : (∫ x, ∑ i, Y i x * f (outsideSum Y N i x) ∂μ) = 0 := by
    rw [integral_finset_sum _ (fun _ _ => integrable_finite μ _)]
    simp only [hcancel, Finset.sum_const_zero]
  have hint : (∫ x, f' (W x) - W x * f (W x) ∂μ) =
      (∫ x, f' (W x) * (1 - Q x) ∂μ) + (∫ x, errSum x ∂μ) := by
    simp_rw [heq]
    rw [integral_sub (integrable_finite μ _) (integrable_finite μ _),
      integral_add (integrable_finite μ _) (integrable_finite μ _), hzero, sub_zero]
  have hNbr (i : ι) (x : Ω) : |neighborhoodSum Y N i x| ≤ (D : ℝ) * b := by
    calc
      _ ≤ ∑ j ∈ N i, |Y j x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ N i, b := Finset.sum_le_sum (fun j _ => hY j x)
      _ = ((N i).card : ℝ) * b := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hD i) hb
  have hErr (i : ι) (x : Ω) : |err i x| ≤ b * ((L : ℝ) * ((D : ℝ) * b)^2) := by
    have ht := abs_taylor_le hd hL (W x) (outsideSum Y N i x)
    have hs : outsideSum Y N i x - W x = -neighborhoodSum Y N i x := by
      dsimp [W]
      rw [← total_sub_outside Y N i x]
      ring
    rw [hs, abs_neg, mul_neg, sub_neg_eq_add] at ht
    simp only [err, abs_mul]
    exact mul_le_mul (hY i x)
      (ht.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hNbr i x) 2) (by positivity)))
      (abs_nonneg _) hb
  have hE : |∫ x, errSum x ∂μ| ≤ (L : ℝ) * (Fintype.card ι : ℝ) * (D : ℝ)^2 * b^3 := by
    apply (abs_integral_le_integral_abs (f := errSum)).trans
    have hpt (x : Ω) : |errSum x| ≤ (L : ℝ) * (Fintype.card ι : ℝ) * (D : ℝ)^2 * b^3 := by
      calc
        _ ≤ ∑ i, |err i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, b * ((L : ℝ) * ((D : ℝ) * b)^2) :=
          Finset.sum_le_sum (fun i _ => hErr i x)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_finite μ _) (integrable_finite μ _) hpt
  have hQ : |∫ x, f' (W x) * (1 - Q x) ∂μ| ≤ M * Real.sqrt (∫ x, (1 - Q x)^2 ∂μ) := by
    apply (abs_integral_le_integral_abs (f := fun x => f' (W x) * (1 - Q x))).trans
    calc
      _ ≤ ∫ x, M * |1 - Q x| ∂μ := by
        apply integral_mono (integrable_finite μ _) (integrable_finite μ _)
        intro x
        change |f' (W x) * (1 - Q x)| ≤ M * |1 - Q x|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hf' _) (abs_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_abs_le_sqrt μ (fun x => 1 - Q x)) hM
  rw [hint]
  exact (abs_add_le _ _).trans (by linarith)

end Paper.FiniteStein
