/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Construction.Trajectory
import all DFPWolfe.Support.FixedPolar.SingleStepLimit
import all ReasLib.Optimization.DFP.Polar.General.Normalized
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2

/-!
# Lemma 5 and Theorem 7. Wolfe ratios and the concrete example
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

open DFP.Polar.General
open DFPWolfe.Support.FixedPolar.SingleStepLimit

namespace Reference

open RadiusBounds (radiusAtSlope radiusCoefficient)

/-- Helper for lem:fixed-geometry. An analytic quantity even in the scale
at zero amplitude changes by at most a constant times the state error,
the amplitude and the square of the scale. -/
private theorem evenVariation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x : E} {f : E → (ℝ × ℝ) → F}
    (hf : AnalyticAt ℝ (Function.uncurry f) (x, 0))
    (heven : ∀ t : ℝ, f x (-t, 0) = f x (t, 0)) :
    ∃ C > 0, ∀ᶠ z in 𝓝 ((x, 0) : E × ℝ × ℝ),
      ‖f z.1 z.2 - f x 0‖ ≤ C * (‖z.1 - x‖ + (|z.2.2| + z.2.1 ^ 2)) := by
  have hdiff : DifferentiableAt ℝ (f x) 0 :=
    (hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  have hzero := Estimates.fderiv_scale_eq_zero_of_even hdiff heven
  have hcomp (y) (hy : y ∈ ({x} : Set E)) : ContDiffAt ℝ 2 (Function.uncurry f) (y, 0) := by
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hf.contDiffAt
  have hderiv (y) (hy : y ∈ ({x} : Set E)) : fderiv ℝ (f y) 0 (1, 0) = 0 := by
    rw [Set.mem_singleton_iff] at hy
    rwa [hy]
  obtain ⟨B, hB, ε, hε, hb⟩ :=
    Estimates.uniformParameterPerturbation isCompact_singleton hcomp hderiv
  obtain ⟨L, S, hS, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  have hs : ContinuousAt (fun z : E × ℝ × ℝ ↦ (x, z.2)) (x, 0) :=
    continuousAt_const.prodMk continuousAt_snd
  have he : ∀ᶠ z : E × ℝ × ℝ in 𝓝 (x, 0), ‖z.2‖ < ε :=
    continuousAt_snd.norm.eventually (Iio_mem_nhds (lt_of_eq_of_lt (norm_zero : ‖(0 : ℝ × ℝ)‖ = 0) hε))
  refine ⟨max L B, lt_max_of_lt_right hB, ?_⟩
  filter_upwards [hS, hs.eventually hS, he] with z hz hy hsmall
  have hL : ‖f z.1 z.2 - f x z.2‖ ≤ L * ‖z.1 - x‖ := by
    simpa only [Function.uncurry, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      sub_self, norm_zero, max_eq_left (norm_nonneg _)] using hLip.norm_sub_le hz hy
  have hB' := hb x (Set.mem_singleton x) z.2.1 z.2.2 hsmall
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f x z.2) _).trans
    (add_le_add (hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (hB'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (abs_nonneg _) (sq_nonneg _)))))

/-- Helper for lem:fixed-geometry. The Armijo ratio and signed slope ratio,
after the common powers of the scale have been canceled. -/
def regularRatios (a τ q ζ η : ℝ) : ℝ × ℝ :=
  let w := radiusAtSlope a τ q
  let d := radiusCoefficient a τ q
  ((2 * d + τ ^ 2 * d ^ 2) / (2 * ζ * q * a * Real.sinc (a * τ) * w),
    η * (q * Real.cos (a * τ) - a * Real.sinc (a * τ)) / (ζ * q * w))

/-- Helper for lem:fixed-geometry. The two quotients have a joint analytic
extension at scale zero when the slope and turn are positive. -/
private theorem regularRatiosAnalytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {a τ q ζ η : E → ℝ}
    (ha : AnalyticAt ℝ a z) (ht : AnalyticAt ℝ τ z) (hq : AnalyticAt ℝ q z)
    (hζ : AnalyticAt ℝ ζ z) (hη : AnalyticAt ℝ η z)
    (ha₀ : 0 < a z) (ht₀ : τ z = 0) (hq₀ : 0 < q z) (hζ₀ : ζ z = 1) :
    AnalyticAt ℝ (fun y ↦ regularRatios (a y) (τ y) (q y) (ζ y) (η y)) z := by
  have hz : a z * τ z = 0 := by rw [ht₀, mul_zero]
  have hs := Normalized.analyticAt_sinc_zero.comp_of_eq (ha.mul ht) hz
  have hd := RadiusBounds.radiusCoefficientAlong_analyticAt ha ht hq ht₀
  have hw : AnalyticAt ℝ (fun y ↦ radiusAtSlope (a y) (τ y) (q y)) z := by
    simp only [RadiusBounds.radiusAtSlope_eq_one_add_sq]
    exact analyticAt_const.add ((ht.pow 2).mul hd)
  have hw₀ : radiusAtSlope (a z) (τ z) (q z) = 1 := by
    simp only [ht₀, RadiusBounds.radiusAtSlope_def, mul_zero, Real.cos_zero,
      zero_mul, add_zero]
  apply AnalyticAt.prod
  · refine ((analyticAt_const.mul hd).add ((ht.pow 2).mul (hd.pow 2))).div
      (((((analyticAt_const.mul hζ).mul hq).mul ha).mul hs).mul hw) ?_
    simp only [hz, hζ₀, hw₀, Real.sinc_zero]
    positivity
  · refine (hη.mul ((hq.mul (Real.analyticAt_cos.comp (ha.mul ht))).sub (ha.mul hs))).div
      ((hζ.mul hq).mul hw) ?_
    simp only [hζ₀, hw₀]
    positivity

/-- Helper for lem:fixed-geometry. Reversing the independent scale does
not change either regularized quotient. -/
theorem regularRatios_neg (a τ q ζ η : ℝ) :
    regularRatios a (-τ) q ζ η = regularRatios a τ q ζ η := by
  simp only [regularRatios, RadiusBounds.radiusCoefficient_def, RadiusBounds.radiusAtSlope_def,
    mul_neg, neg_mul, neg_div, Real.sinc_neg, Real.cos_neg, Real.sin_neg, neg_neg, neg_sq]

/-- Helper for lem:fixed-geometry. The two leading coefficients in
eq:fixed-wolfe-ratios are determined by the remaining normalized slope. -/
theorem regularRatios_zero {a q m : ℝ} (ha : 0 < a) (hq : 0 < q) (he : q - a = m) :
    regularRatios a 0 q 1 1 = ((1 + m / q) / 2, m / q) := by
  simp only [regularRatios, RadiusBounds.radiusCoefficient_zero, RadiusBounds.radiusAtSlope_def,
    one_mul, mul_zero, zero_mul, Real.sinc_zero, Real.cos_zero, mul_one, add_zero,
    zero_pow two_ne_zero, he]
  congr 1
  rw [← he]
  field_simp
  ring

variable (p : Reference)

/-- Helper for lem:fixed-geometry. Both signed ratio pairs for a cycle as
functions of the incoming state, the scale and the independent amplitude. -/
def cycleRatios (x u : ℝ × ℝ) : (ℝ × ℝ) × ℝ × ℝ :=
  (regularRatios (p.firstTurn x) u.1 (Normalized.slope (p.γ, x)) 1 (Real.exp (-u.2)),
    regularRatios p.secondTurn u.1 (Normalized.slope (p.oddOutput x u)) (Real.exp (-u.2)) 1)

/-- Helper for lem:fixed-geometry. The even reference curvature ratio. -/
def evenWeight : ℝ := p.o / Normalized.slope (p.γ, p.center)

/-- Helper for lem:fixed-geometry. The odd reference curvature ratio. -/
def oddWeight : ℝ := p.e / Normalized.slope (cycleState p.γ p.o)

/-- Helper for lem:fixed-geometry. Both remaining slopes are strictly
between zero and their incoming reference slopes. -/
theorem weightBounds :
    p.evenWeight ∈ Set.Ioo 0 1 ∧ p.oddWeight ∈ Set.Ioo 0 1 := by
  have he := p.odd_pos.trans p.lt
  have heq : p.o < Normalized.slope (p.γ, p.center) := sub_pos.mp p.firstTurn_pos
  have hoq : p.e < Normalized.slope (cycleState p.γ p.o) := by
    rw [Estimates.slope_eq_original, slope_cycleState p.gamma_pos.ne' p.odd_pos.ne']
    exact sub_pos.mp p.return_pos
  exact ⟨⟨div_pos p.odd_pos (p.odd_pos.trans heq), (div_lt_one (p.odd_pos.trans heq)).mpr heq⟩,
    ⟨div_pos he (he.trans hoq), (div_lt_one (he.trans hoq)).mpr hoq⟩⟩

/-- Helper for lem:fixed-geometry. The two reference slopes are positive. -/
theorem referenceSlopes :
    0 < Normalized.slope (p.γ, p.center) ∧ 0 < Normalized.slope (cycleState p.γ p.o) := by
  rw [p.evenSlope, Estimates.slope_eq_original, slope_cycleState p.gamma_pos.ne' p.odd_pos.ne']
  have he := p.odd_pos.trans p.lt
  exact ⟨add_pos he (one_div_pos.mpr (mul_pos p.gamma_pos he)),
    add_pos p.odd_pos (one_div_pos.mpr (mul_pos p.gamma_pos p.odd_pos))⟩

/-- Helper for lem:fixed-geometry. The actual first matrix update is used
in the analytic extension of the second ratio pair. -/
private theorem cycleRatiosAnalytic :
    AnalyticAt ℝ (Function.uncurry p.cycleRatios) (p.center, 0) := by
  have hc : 0 < p.center.1 := mul_pos p.gamma_pos (p.odd_pos.trans p.lt)
  have hx : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ (p.γ, z.1)) (p.center, 0) :=
    analyticAt_const.prod analyticAt_fst
  have he := RadiusBounds.slopeAlong_analyticAt hx hc.ne'
  have hy := p.oddOutput_analytic hc p.firstTurn_pos
  have hC : (p.oddOutput p.center 0).2.1 ≠ 0 := by
    rw [p.oddOutput_zero, cycleState_apply]
    exact (mul_pos p.gamma_pos p.odd_pos).ne'
  have ho := RadiusBounds.slopeAlong_analyticAt hy hC
  have ht : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ z.2.1) (p.center, 0) :=
    analyticAt_fst.comp analyticAt_snd
  have hζ : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ × ℝ ↦ Real.exp (-z.2.2)) (p.center, 0) :=
    (analyticAt_snd.comp analyticAt_snd).neg.rexp'
  have hζ₀ : Real.exp (-(0 : ℝ)) = 1 := by rw [neg_zero, Real.exp_zero]
  have hq : 0 < Normalized.slope (p.oddOutput p.center 0) := by
    rw [p.oddOutput_zero]
    exact p.referenceSlopes.2
  exact (regularRatiosAnalytic (he.sub analyticAt_const) ht he analyticAt_const hζ
    p.firstTurn_pos rfl p.referenceSlopes.1 rfl).prod
      (regularRatiosAnalytic analyticAt_const ht ho hζ analyticAt_const
        p.return_pos rfl hq hζ₀)

/-- Helper for lem:fixed-geometry. The two limiting pairs at the center of
the invariant neighborhood. -/
theorem cycleRatios_zero :
    p.cycleRatios p.center 0 =
      (((1 + p.evenWeight) / 2, p.evenWeight), (1 + p.oddWeight) / 2, p.oddWeight) := by
  have he : Normalized.slope (p.γ, p.center) - p.firstTurn p.center = p.o := by
    rw [firstTurn, sub_sub_cancel]
  have ho : Normalized.slope (cycleState p.γ p.o) - p.secondTurn = p.e := by
    rw [Estimates.slope_eq_original, slope_cycleState p.gamma_pos.ne' p.odd_pos.ne',
      secondTurn, sub_sub_cancel]
  have hreturn : 0 < p.secondTurn := p.return_pos
  simp only [cycleRatios, Prod.fst_zero, Prod.snd_zero, neg_zero, Real.exp_zero,
    p.oddOutput_zero, regularRatios_zero p.firstTurn_pos p.referenceSlopes.1 he,
    regularRatios_zero hreturn p.referenceSlopes.2 ho, evenWeight, oddWeight]

/-- Helper for lem:fixed-geometry. The ratio error is uniform over every
cycle and all sufficiently small initial scales, including the odd phase
computed with the output of the adaptive first step. -/
theorem cycleRatioBounds {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → ∀ j,
      let z := p.orbit β τ j
      ‖p.cycleRatios z.2 (inputs β z.1) - p.cycleRatios p.center 0‖ ≤
        C * z.1 ^ (1 + β) := by
  have heven (s : ℝ) : p.cycleRatios p.center (-s, 0) = p.cycleRatios p.center (s, 0) := by
    simp only [cycleRatios, oddOutput, Normalized.stage_neg, regularRatios_neg]
  obtain ⟨D, hD, hnear⟩ := evenVariation p.cycleRatiosAnalytic heven
  have hexp : 0 < 1 + β := by positivity
  have hin : Tendsto (fun z : Boundary ↦ (z.2, inputs β z.1))
      (𝓝 ((0, p.center) : Boundary)) (𝓝 (p.center, 0)) := by
    have hc : Continuous (fun z : Boundary ↦ (z.2, inputs β z.1)) := by
      unfold inputs
      fun_prop (disch := positivity)
    have hz : inputs β 0 = 0 := by
      rw [inputs, Real.zero_rpow hexp.ne']
      rfl
    rw [← hz]
    exact hc.tendsto ((0, p.center) : Boundary)
  obtain ⟨B, hB, _, _, _, _, ε, hε, ho⟩ := p.uniformOrbit hβ hβ' (hin.eventually hnear)
  have hC : 0 < D * (B + 2) := by positivity
  refine ⟨_, hC, min ε 1, lt_min hε zero_lt_one, ?_⟩
  intro τ hτ hs j z
  obtain ⟨hs', hτ'⟩ := lt_min_iff.mp hs
  obtain ⟨ht, hb⟩ := ho τ hτ hs'
  have hpos : 0 < z.1 := ht.pos j
  have hu : z.1 ≤ τ := ht.decreasing.antitone (Nat.zero_le j)
  have hsq := (amplitudeBounds hpos (hu.trans hτ'.le) hβ hβ').1
  have hv := Real.rpow_pos_of_pos hpos (1 + β)
  apply (hb j).trans
  rw [mul_assoc]
  dsimp only [inputs]
  rw [abs_of_pos hv]
  have herr : ‖z.2 - p.center‖ ≤ B * z.1 ^ (1 + β) := (ht.errors j).1
  apply mul_le_mul_of_nonneg_left _ hD.le
  linarith only [herr, hsq]

end Reference

namespace Adaptive

open Reference
open DFP.Polar (radiusRatioOf omegaOf)
open RadiusBounds (radiusAtSlope radiusCoefficient)

/-- Helper for lem:fixed-geometry. The actual Armijo ratio and signed
curvature ratio for the prescribed values and gradients on a physical chord. -/
def signedRatios (p : Reference) (β τ : ℝ) (k : ℕ) : ℝ × ℝ :=
  let s := point p β τ (k + 1) - point p β τ k
  let h := inner ℝ (gradients p β τ k) s
  ((radius p β τ k ^ 2 / 2 - radius p β τ (k + 1) ^ 2 / 2) / (-h),
    inner ℝ (gradients p β τ (k + 1)) s / h)

/-- Helper for lem:fixed-geometry. The two regularized quotients agree
exactly with the radial endpoint formulas after canceling the common
positive radial and trigonometric factors. -/
private theorem radialRatios {a t u q ζ η : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hs : 0 < Real.sin (a * t)) :
    let w := radiusAtSlope a t q
    let h := ζ * (u * w) * u * (t * q) * Real.sin (a * t)
    (((u * w) ^ 2 / 2 - u ^ 2 / 2) / h,
      η * u ^ 2 * Real.sin (a * t) * (Real.sin (a * t) - t * q * Real.cos (a * t)) / (-h)) =
      regularRatios a t q ζ η := by
  intro w h
  let d := radiusCoefficient a t q
  have hsin : Real.sin (a * t) = a * t * Real.sinc (a * t) :=
    (RadiusBounds.mul_sinc_eq_sin _).symm
  have hn : (u * w) ^ 2 / 2 - u ^ 2 / 2 = (u ^ 2 * t ^ 2 / 2) * (2 * d + t ^ 2 * d ^ 2) := by
    dsimp only [w, d]
    rw [RadiusBounds.radiusAtSlope_eq_one_add_sq]
    ring
  have hh : h = (u ^ 2 * t ^ 2 / 2) * (2 * ζ * q * a * Real.sinc (a * t) * w) := by
    dsimp only [h]
    rw [hsin]
    ring
  have hp : η * u ^ 2 * Real.sin (a * t) * (Real.sin (a * t) - t * q * Real.cos (a * t)) =
      -(u ^ 2 * t * Real.sin (a * t)) * (η * (q * Real.cos (a * t) - a * Real.sinc (a * t))) := by
    rw [hsin]
    ring
  have hm : -h = -(u ^ 2 * t * Real.sin (a * t)) * (ζ * q * w) := by
    dsimp only [h]
    ring
  have hd : 0 < u ^ 2 * t ^ 2 / 2 := by positivity
  have hc := mul_pos (mul_pos (sq_pos_of_pos hu) ht) hs
  apply Prod.ext
  · dsimp only [regularRatios]
    rw [hn, hh, mul_div_mul_left _ _ hd.ne']
  · dsimp only [regularRatios]
    rw [hp, hm, mul_div_mul_left _ _ (neg_ne_zero.mpr hc.ne')]

variable {p : Reference} {a₀ A₀ c₁ c₂ β τ κ : ℝ}

/-- Helper for lem:fixed-geometry. At either phase the model quotients
are evaluated at the incoming normalized matrix and the actual multipliers. -/
theorem Data.signedRatios_eq (d : Data p a₀ A₀ c₁ c₂ β τ κ) (k : ℕ)
    {x : State} {a t : ℝ} (ht : 0 < t)
    (hx : matrix p β τ k = rawMatrix x t) (ha : turn p β τ k = a * t) :
    signedRatios p β τ k =
      regularRatios a t (Normalized.slope x) (multiplier p β τ k) (multiplier p β τ (k + 1)) := by
  obtain ⟨_, _, hδ, hδπ, _, _⟩ := d.feasible k
  rw [ha] at hδ hδπ
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hr := d.radialStep k
  simp only [signedRatios, gradients, point, Geometry.point_def, angle_succ]
  rw [DFP.Polar.WolfeRatios.radial_start_pairing _ _ _ _ _ _ hr,
    DFP.Polar.WolfeRatios.radial_end_pairing _ _ _ _ _ _ hr, neg_neg, ← hr, hx, ha,
    DFP.Polar.radiusRatioOf_def, rawSlope]
  have hu := zero_lt_one.trans (d.outside (k + 1))
  simpa only [RadiusBounds.radiusAtSlope_def] using
    radialRatios (q := Normalized.slope x) (ζ := multiplier p β τ k)
      (η := multiplier p β τ (k + 1)) ht hu hsin

/-- Helper for lem:fixed-geometry. The two signed ratio pairs of the
original orbit coincide with the single analytic cycle evaluated at its
actual scale and amplitude. -/
theorem Data.cycleRatios_eq (d : Data p a₀ A₀ c₁ c₂ β τ κ) (j : ℕ) :
    let z := p.orbit β τ j
    (signedRatios p β τ (2 * j), signedRatios p β τ (2 * j + 1)) =
      p.cycleRatios z.2 (inputs β z.1) := by
  intro z
  have ht : 0 < z.1 := by
    simpa only [b, Nat.mul_div_cancel_left _ Nat.zero_lt_two] using d.positive (2 * j)
  have hE : matrix p β τ (2 * j) = rawMatrix (p.γ, z.2) z.1 :=
    DFP.twoStepSequence_even _ _ j
  have hO : matrix p β τ (2 * j + 1) = rawMatrix (p.oddOutput z.2 (inputs β z.1)) z.1 :=
    DFP.twoStepSequence_odd _ _ j
  have ha : turn p β τ (2 * j) = p.firstTurn z.2 * z.1 := DFP.twoStepSequence_even _ _ j
  have hb : turn p β τ (2 * j + 1) = p.secondTurn * z.1 := DFP.twoStepSequence_odd _ _ j
  have hidx : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
  rw [d.signedRatios_eq _ ht hE ha, d.signedRatios_eq _ ht hO hb]
  simp only [multiplier, hidx, DFP.twoStepSequence_even, DFP.twoStepSequence_odd,
    cycleRatios, inputs, z]

/-- Helper for lem:fixed-geometry. The two errors of eq:fixed-wolfe-ratios
on the original chord, using the prescribed function values and gradients. -/
def RatioBounds (p : Reference) (β τ : ℝ) (k : ℕ) (w R : ℝ) : Prop :=
  let s := point p β τ (k + 1) - point p β τ k
  let h := inner ℝ (gradients p β τ k) s
  |(radius p β τ k ^ 2 / 2 - radius p β τ (k + 1) ^ 2 / 2) / (-h) - (1 + w) / 2| ≤ R ∧
    |(|inner ℝ (gradients p β τ (k + 1)) s| / |h|) - w| ≤ R

/-- Helper for lem:fixed-geometry. Taking absolute values of the two
directional derivatives preserves the error about a positive limit. -/
private theorem ratioBoundsOfSigned {k : ℕ} {w R : ℝ} (hw : 0 < w)
    (h : ‖signedRatios p β τ k - ((1 + w) / 2, w)‖ ≤ R) : RatioBounds p β τ k w R := by
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
    max_le_iff] at h
  refine ⟨h.1, ?_⟩
  have he := abs_abs_sub_abs_le_abs_sub (signedRatios p β τ k).2 w
  rw [abs_of_pos hw] at he
  simpa only [signedRatios, abs_div] using he.trans h.2

/-- Helper for lem:fixed-geometry. Uniform two-phase error bounds for
every prescribed trajectory with the geometric estimates of Lemma 5. -/
theorem wolfeRatioBounds (p : Reference) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε →
      ∀ {a₀ A₀ c₁ c₂ κ : ℝ}, Data p a₀ A₀ c₁ c₂ β τ κ → ∀ j,
        let R := C * (p.orbit β τ j).1 ^ (1 + β)
        RatioBounds p β τ (2 * j) p.evenWeight R ∧
          RatioBounds p β τ (2 * j + 1) p.oddWeight R := by
  obtain ⟨C, hC, ε, hε, hb⟩ := p.cycleRatioBounds hβ hβ'
  refine ⟨C, hC, ε, hε, ?_⟩
  intro τ hτ hs a₀ A₀ c₁ c₂ κ d j
  have h := hb τ hτ hs j
  dsimp only at h
  rw [← d.cycleRatios_eq j, p.cycleRatios_zero, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    max_le_iff] at h
  exact ⟨ratioBoundsOfSigned p.weightBounds.1.1 h.1,
    ratioBoundsOfSigned p.weightBounds.2.1 h.2⟩

end Adaptive

namespace Adaptive

variable {p : Reference} {a₀ A₀ c₁ c₂ β τ κ : ℝ}

/-- Helper for lem:fixed-geometry. The logarithms of the original radial
factors telescope without pairing even and odd indices. Every unpaired
tail product converges to the corresponding prescribed radius. -/
theorem Data.radiusProduct (d : Data p a₀ A₀ c₁ c₂ β τ κ) (ha : 0 < a₀) (k : ℕ) :
    HasProd (fun j : ℕ ↦ factor p β τ (k + j)) (radius p β τ k) := by
  let r := radius p β τ
  let w := factor p β τ
  have hr (j : ℕ) : 0 < r j := zero_lt_one.trans (d.outside j)
  have hw (j : ℕ) : 1 < w j :=
    sub_pos.mp ((div_pos (sq_pos_of_pos (d.positive j)) ha).trans_le (d.margins j).2.2.1)
  have hp (j : ℕ) : 0 < w (k + j) := zero_lt_one.trans (hw _)
  have hlog (j : ℕ) :
      Real.log (r (k + j)) = Real.log (w (k + j)) + Real.log (r (k + j + 1)) := by
    rw [← Real.log_mul (hp j).ne' (hr _).ne']
    exact congrArg Real.log (d.balance _)
  have hsum (n : ℕ) : ∑ j ∈ Finset.range n, Real.log (w (k + j)) =
      Real.log (r k) - Real.log (r (k + n)) := by
    induction n with
    | zero => rw [Finset.sum_range_zero, Nat.add_zero, sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]
      linarith only [hlog n]
  have ht : Tendsto (fun j : ℕ ↦ r (k + j)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.add_comm _ k] using
      d.radialLimit.comp (tendsto_add_atTop_nat k)
  have hseries : HasSum (fun j ↦ Real.log (w (k + j))) (Real.log (r k)) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ Real.log_nonneg (hw _).le) _).mpr
    simp only [hsum]
    simpa only [Real.log_one, sub_zero] using (ht.log one_ne_zero).const_sub (Real.log (r k))
  simpa only [Real.exp_log (hr k)] using Real.hasProd_of_hasSum_log hp hseries

end Adaptive

namespace Example

open Reference
open DFP.Polar (radiusRatioOf)

/-- Helper for thm:concrete. The cycle scale is used at both steps
before the diagonal is reset. -/
abbrev b (β τ : ℝ) := Adaptive.b concrete β τ

/-- Helper for thm:concrete. The raw matrix sequence at both phases. -/
abbrev matrix (β τ : ℝ) := Adaptive.matrix concrete β τ

/-- Helper for thm:concrete. Alternating radial gradient multipliers. -/
abbrev multiplier (β τ : ℝ) := Adaptive.multiplier concrete β τ

/-- Helper for thm:concrete. The actual angular increments of the recursion. -/
abbrev turn (β τ : ℝ) := Adaptive.turn concrete β τ

/-- Helper for thm:concrete. Angle lifted to the real line. -/
abbrev angle (β τ : ℝ) := Adaptive.angle concrete β τ

/-- Helper for thm:concrete. Ratio of successive radii. -/
abbrev factor (β τ : ℝ) := Adaptive.factor concrete β τ

/-- Helper for thm:concrete. The prescribed radial sequence. -/
abbrev radius (β τ : ℝ) := Adaptive.radius concrete β τ

/-- Helper for thm:concrete. The planar centers of the interpolation balls. -/
abbrev point (β τ : ℝ) := Adaptive.point concrete β τ

/-- Helper for thm:concrete. The gradient data at the centers. -/
abbrev gradients (β τ : ℝ) := Adaptive.gradients concrete β τ

/-- Helper for thm:concrete. Formula eq:objective with the support
radii from eq:fixed-support. -/
abbrev objective (β τ σ : ℝ) := Adaptive.objective concrete β τ σ

/-- Helper for thm:concrete. The unreduced angle increments equal
the chosen turns at every physical index. -/
theorem angle_succ (β τ : ℝ) (k : ℕ) :
    angle β τ (k + 1) = angle β τ k + turn β τ k := Finset.sum_range_succ _ _

/-- Helper for thm:concrete. A bound on the gradient perturbation
valid at every index. -/
theorem multiplierBounds (β τ : ℝ) (k : ℕ) (hb : 0 < b β τ k) :
    0 < multiplier β τ k ∧ |multiplier β τ k - 1| ≤ b β τ k ^ (1 + β) :=
  Adaptive.multiplierBounds concrete β τ k hb

/-- Helper for thm:concrete. The two steps of each cycle give the
raw recursion, feasibility and strict Wolfe margins at every index. -/
theorem allSteps {β τ B l L : ℝ} (ht : concrete.Tube β τ B l L)
    (hf : ∀ j, concrete.FeasibleCycle β (concrete.orbit β τ j) ∧
      CycleMargins β (concrete.orbit β τ j)) (k : ℕ) :
    Feasible (matrix β τ k) (turn β τ k) (multiplier β τ k) (multiplier β τ (k + 1)) ∧
    Margins (matrix β τ k) (turn β τ k) (multiplier β τ k) (multiplier β τ (k + 1)) (b β τ k) ∧
    matrix β τ (k + 1) = DFP.Polar.matrixStep (matrix β τ k) (turn β τ k)
      (multiplier β τ k) (multiplier β τ (k + 1)) :=
  Adaptive.allSteps ht hf k

/-- Helper for thm:concrete. The fixed reference has geometric bounds 1/2 and 2. -/
abbrev Data (β τ κ : ℝ) := Adaptive.Data concrete 2 2 (1 / 4) (1 / 2) β τ κ

/-- Helper for lem:fixed-geometry (Lemma 5). For the fixed matrices, uniformly in
the starting scale, the polar points are separated on the scale of their
turns, have radii tending to one and accumulate on the entire unit circle. -/
theorem geometry {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ κ > 0, ∃ ε > 0, ∀ τ : ℝ, 0 < τ → τ < ε → Data β τ κ :=
  Adaptive.geometry zero_lt_two zero_lt_two hβ hβ' (eventuallyMargins hβ)

/-- Helper for thm:concrete. The actual inverse Hessian approximation in
the original coordinates. -/
abbrev inverseHessian (β τ : ℝ) := Adaptive.inverseHessian concrete β τ

/-- Helper for thm:concrete. The positive step length of Lemma 3(i). -/
abbrev stepLength (β τ : ℝ) := Adaptive.stepLength concrete β τ

/-- eq:fixed-initial. Before the first turn the raw polar matrix is the
matrix in the manuscript and the actual inverse approximation is its stated
inverse. This holds independently of the correction exponent. -/
theorem initialMatrices (β : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    matrix β τ 0 = !![9 / (4 * τ ^ 2), 3 / (2 * τ); 3 / (2 * τ), 2] ∧
      inverseHessian β τ 0 = !![8 / 9 * τ ^ 2, -(2 / 3) * τ; -(2 / 3) * τ, 1] := by
  have he : (concrete.γ, concrete.center) = ((9 / 4, 3 / 2, 2) : State) := by
    norm_num [center, concrete]
  have hz : matrix β τ 0 = !![9 / (4 * τ ^ 2), 3 / (2 * τ); 3 / (2 * τ), 2] := by
    have heven (j : ℕ) : matrix β τ (2 * j) = concrete.evenMatrix (concrete.orbit β τ j) := by
      rw [matrix, Adaptive.matrix, DFP.twoStepSequence_even]
    have hzero : matrix β τ 0 = concrete.evenMatrix (concrete.orbit β τ 0) := heven 0
    simp only [hzero, orbit, evenMatrix, he, rawEntries, RealSymmetric2.matrix_eq, div_div]
  have hrot : DFP.Polar.rotationMatrix (angle β τ 0) = 1 := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [angle, Adaptive.angle, DFP.Polar.rotationMatrix_def]
  refine ⟨hz, ?_⟩
  rw [inverseHessian, Adaptive.inverseHessian]
  simp only [angle, matrix] at hrot hz
  rw [hrot, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hz]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  all_goals ring

/-- Helper for eq:fixed-feedback. The two initial turns are equal to the
starting scale, with only the middle gradient corrected. -/
theorem initialTurns (τ : ℝ) :
    turn (1 / 2) τ 0 = τ ∧ turn (1 / 2) τ 1 = τ ∧
    multiplier (1 / 2) τ 0 = 1 ∧ multiplier (1 / 2) τ 1 = Real.exp (-(τ ^ (3 / 2 : ℝ))) ∧
      multiplier (1 / 2) τ 2 = 1 := by
  have hturn (j : ℕ) : turn (1 / 2) τ (2 * j) = concrete.firstTurn
        (concrete.orbit (1 / 2) τ j).2 * (concrete.orbit (1 / 2) τ j).1 ∧
      turn (1 / 2) τ (2 * j + 1) = concrete.secondTurn * (concrete.orbit (1 / 2) τ j).1 := by
    simp only [turn, Adaptive.turn, DFP.twoStepSequence_even, DFP.twoStepSequence_odd, and_self]
  have hζ (j : ℕ) : multiplier (1 / 2) τ (2 * j) = 1 ∧
      multiplier (1 / 2) τ (2 * j + 1) = Real.exp (-((concrete.orbit (1 / 2) τ j).1 ^
        (3 / 2 : ℝ))) := by
    have hpow : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
    simp only [multiplier, Adaptive.multiplier, DFP.twoStepSequence_even,
      DFP.twoStepSequence_odd, hpow, and_self]
  have ht := hturn 0
  simp only [orbit, concreteValues.1, concreteValues.2.1, one_mul] at ht
  exact ⟨ht.1, ht.2, (hζ 0).1, (hζ 0).2, (hζ 1).1⟩

variable {β τ κ : ℝ}

/-- Helper for thm:concrete. The radial recurrence in the form used in
the polar search and secant equations. -/
theorem Data.radialStep (d : Data β τ κ) (k : ℕ) :
    radius β τ (k + 1) * radiusRatioOf (matrix β τ k) (turn β τ k) = radius β τ k :=
  Adaptive.Data.radialStep d k

/-- Helper for thm:concrete. Every physical inverse matrix is positive definite. -/
theorem Data.positiveDefinite (d : Data β τ κ) (k : ℕ) : (inverseHessian β τ k).PosDef :=
  Adaptive.Data.positiveDefinite d k

/-- Helper for thm:concrete. The chord between the prescribed centers
is precisely the DFP step with the positive polar step length. -/
theorem Data.chord (d : Data β τ κ) (k : ℕ) :
    0 < stepLength β τ k ∧
    DFP.steps (stepLength β τ) (DFP.directions (inverseHessian β τ) (gradients β τ)) k =
      point β τ (k + 1) - point β τ k :=
  Adaptive.Data.chord d k

/-- Helper for thm:concrete. The secant product is positive and the
updated physical inverse is exactly the next rotated inverse matrix. -/
theorem Data.inverseStep (d : Data β τ κ) (k : ℕ) :
    let s := WithLp.ofLp (point β τ (k + 1) - point β τ k)
    let y := WithLp.ofLp (gradients β τ (k + 1) - gradients β τ k)
    0 < s ⬝ᵥ y ∧ inverseHessian β τ (k + 1) =
      Matrix.inverseDFPUpdate (inverseHessian β τ k) s y :=
  Adaptive.Data.inverseStep d k

/-- Helper for thm:concrete. Realization of the actual classical DFP orbit
for a function with the prescribed gradients. -/
theorem Data.isOrbit (d : Data β τ κ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ k, HasGradientAt f (gradients β τ k) (point β τ k)) :
    DFP.IsOrbit f (stepLength β τ) (point β τ) (gradients β τ) (inverseHessian β τ) :=
  Adaptive.Data.isOrbit d hg

/-- Helper for thm:concrete. The strict scalar margins give the actual
strong Wolfe inequalities for the same objective at every index. -/
theorem Data.strongWolfe (d : Data β τ κ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ k, HasGradientAt f (gradients β τ k) (point β τ k))
    (hv : ∀ k, f (point β τ k) = (1 / 2 : ℝ) * radius β τ k ^ 2) (k : ℕ) :
    LineSearch.IsStrongWolfe (1 / 4) (1 / 2) f (point β τ k) (point β τ (k + 1) - point β τ k) := by
  apply Adaptive.Data.strongWolfe d hg _ _ _ hv k
  all_goals norm_num

/-- Helper for thm:concrete. The actual gradient norms converge to one
because both the radii and the radial multipliers do. -/
theorem Data.gradientLimit (d : Data β τ κ) (hβ : 0 < β) :
    Tendsto (fun k ↦ ‖gradients β τ k‖) atTop (𝓝 1) :=
  Adaptive.Data.gradientLimit d hβ

/-- Helper for thm:concrete. The assertions of Theorem 7 for the explicit
objective and all the iterates, with an arbitrary exponent in the open unit interval. -/
abbrev Conclusion (β τ σ : ℝ) := Adaptive.Conclusion concrete (1 / 4) (1 / 2) β τ σ

/-- Helper for thm:concrete. The same fixed reference parameters work
for every admissible exponent. The separation constant is uniform in the
initial scale, which may be chosen after the support width. -/
theorem fixedParameters (hβ : 0 < β) (hβ' : β < 1) :
    ∃ κ > 0, ∀ σ : ℝ, 0 < σ → σ < κ / 4 → ∃ ε > 0,
      ∀ τ : ℝ, 0 < τ → τ < ε → Data β τ κ ∧ Conclusion β τ σ := by
  have hc₁ : (0 : ℝ) < 1 / 4 := by norm_num
  have hc₁₂ : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hc₂ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨κ, hκ, hreal⟩ :=
    Adaptive.realization hc₁ hc₁₂ hc₂ hβ hβ' (half_pos zero_lt_one) (geometry hβ hβ')
  refine ⟨κ, hκ, ?_⟩
  intro σ hσ hσκ
  obtain ⟨t, ht, h⟩ := hreal σ hσ hσκ
  refine ⟨t, ht, ?_⟩
  intro τ hτ hs
  obtain ⟨d, _, hc⟩ := h τ hτ hs
  exact ⟨d, hc⟩

/-- thm:concrete (Theorem 7). The manuscript's explicit adaptive DFP orbit
has strong Wolfe constants 1/4 and 1/2, gradient norms tending to one and
the entire unit circle as cluster set for a strongly convex objective
with a globally 1/2-Hölder Hessian. See `Conclusion` for the full statement. -/
theorem concreteCounterexample :
    ∃ κ > 0, ∀ σ : ℝ, 0 < σ → σ < κ / 4 → ∃ ε > 0,
      ∀ τ : ℝ, 0 < τ → τ < ε → Data (1 / 2) τ κ ∧ Conclusion (1 / 2) τ σ := by
  apply fixedParameters
  · norm_num
  · norm_num

end Example

end DFPWolfe.AdaptivePolar
