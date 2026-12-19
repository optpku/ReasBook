/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Oscillation
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Wells

/-!
# A scaled-direction example with compact sublevels and finitely many stationary points

The slowly decreasing function values away from the sampling heights
are supplied by the profile. On each of the two axes the horizontal
curvature is the negative sixth power of the height.
-/

noncomputable section

namespace SunYuan.ScaledWells

open Filter Topology Module.End
open SunYuan.WolfeWells (W r)
local notation "V" => EuclideanSpace ℝ (Fin 2)

def F (y : V) : ℝ := profile (y 1) + (y 1)^8 * (16:ℝ)⁻¹ +
  8 * r y ^ 4 + (y 1)^6 * (8 * r y ^ 4 - r y ^ 2 * (2:ℝ)⁻¹)

theorem smooth : ContDiff ℝ 2 F := by
  have hp : ContDiff ℝ 2 (fun x : V => x 0) := (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff
  have hq : ContDiff ℝ 2 (fun x : V => x 1) := (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff
  have hr : ContDiff ℝ 2 r := hp.mul (hp.sub contDiff_const)
  have h8 : ContDiff ℝ 2 (fun x : V => 8 * r x^4) := contDiff_const.mul (hr.pow 4)
  exact (((profile_smooth.comp hq).add ((hq.pow 8).mul contDiff_const)).add h8).add
    ((hq.pow 6).mul (h8.sub ((hr.pow 2).mul contDiff_const)))

theorem lower (y : V) : 8 * r y ^ 4 + (y 1)^6 ≤ F y := by
  have h₁ := coefficient_lower (y 1)
  have h₂ : -1 ≤ 8 * r y ^ 4 - r y ^ 2 * (2:ℝ)⁻¹ := by
    linarith [sq_nonneg (4 * r y ^ 2 - 1), sq_nonneg (r y ^ 2)]
  have hv : 0 ≤ (y 1)^6 := by positivity
  unfold F profile
  linarith only [mul_le_mul_of_nonneg_left h₁ hv, mul_le_mul_of_nonneg_left h₂ hv,
    hv, show 0 ≤ (y 1)^8 by positivity]

theorem compact (w : V) : IsCompact (negativeCurvatureLevelSet Set.univ F w) := by
  have closed : IsClosed (negativeCurvatureLevelSet Set.univ F w) :=
    isClosed_univ.inter (isClosed_Iic.preimage smooth.continuous)
  apply (isCompact_closedBall (0 : V) (Real.sqrt (F w + 6))).of_isClosed_subset closed
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hs := (lower y).trans (show F y ≤ F w from hy.2)
  have h₁ : (y 0)^2 ≤ 2 * r y + 1 := by unfold r; linarith [sq_nonneg (y 0 - 1)]
  have h₂ : (y 1)^2 ≤ (y 1)^6 + 1 := by
    rcases le_total ((y 1)^2) 1 with h|h
    · linarith [show 0 ≤ (y 1)^6 by positivity]
    have he := pow_le_pow_right₀ h (show 1 ≤ 3 by decide)
    rw [pow_one, ← pow_mul, show (2:ℕ) * 3 = 6 from rfl] at he
    linarith
  linarith only [hs,h₁,h₂,sq_nonneg (r y - 1), sq_nonneg (r y ^ 2 - 1),
    sq_nonneg (r y ^ 2)]

def g₁ (y : V) : ℝ := (2 * y 0 - 1) * r y * (32 * r y ^ 2 * (1 + (y 1)^6) - (y 1)^6)
def g₂ (y : V) : ℝ := G (y 1) + (y 1)^7 * (2:ℝ)⁻¹ +
  6 * (y 1)^5 * (8 * r y ^ 4 - r y ^ 2 * (2:ℝ)⁻¹)

theorem gradient_formula (y : V) :
    gradient F y = g₁ y • W 1 0 + g₂ y • W 0 1 := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let q : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp := p.hasFDerivAt (x := y)
  have hq := q.hasFDerivAt (x := y)
  have hr := hp.mul (hp.sub_const 1)
  have ht := (deriv_profile (q y)).comp_hasFDerivAt y hq
  have h8 := (hr.pow 4).const_mul 8
  have hh := ((ht.add ((hq.pow 8).mul_const ((16:ℝ)⁻¹))).add h8).add
    ((hq.pow 6).mul (h8.sub ((hr.pow 2).mul_const ((2:ℝ)⁻¹))))
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hh using 1
  ext z
  simp [g₁, g₂, r, p, q, W, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two]
  ring

private theorem vertical {u t : ℝ} (hu : (2*u - 1) * (u*(u-1)) *
      (32 * (u*(u-1)) ^ 2 * (1+t^6) - t^6) = 0)
    (ht : G t + t^7 * (2:ℝ)⁻¹ +
      6 * t^5 * (8 * (u*(u-1)) ^ 4 - (u*(u-1)) ^ 2 * (2:ℝ)⁻¹) = 0) : t = 0 := by
  by_contra hn
  have hh : t^6 ≤ t^2 * (1+t^6) := by
    rcases le_total (t^2) 1 with h|h
    · have he := pow_le_pow_of_le_one (sq_nonneg _) h (show 1 ≤ 3 by decide)
      rw [pow_one, ← pow_mul, show (2:ℕ) * 3 = 6 from rfl] at he
      linarith [show 0 ≤ t^8 by positivity]
    have he := mul_le_mul_of_nonneg_right h (show 0 ≤ t^6 by positivity)
    linarith [sq_nonneg t]
  have hx : 0 < first t + t^2/2 + 6 * (8*(u*(u-1))^4 - (u*(u-1))^2 * (2:ℝ)⁻¹) := by
    have hp := first_nonneg t
    have hq := sq_pos_of_ne_zero hn
    rcases mul_eq_zero.mp hu with h|h
    · rcases mul_eq_zero.mp h with h|h
      · rw [show u = 1/2 by linarith]; linarith
      · rw [h]; linarith
    have he : 32 * (u*(u-1)) ^ 2 ≤ t^2 := by
      apply le_of_mul_le_mul_right _ (show 0 < 1+t^6 by positivity)
      linarith only [h,hh]
    linarith only [he, hp, hq, show 0 ≤ (u*(u-1))^4 by positivity]
  apply (mul_ne_zero (pow_ne_zero 5 hn) hx.ne')
  unfold G at ht
  linarith only [ht]

theorem finite (w : V) :
    Set.Finite (negativeCurvatureStationaryPointsInLevelSet Set.univ F w) := by
  apply (Set.finite_singleton (W 0 0) |>.insert (W 1 0) |>.insert (W (1/2) 0)).subset
  intro y hy
  have hz : gradient F y = 0 := by
    have h : HasFDerivAt F 0 y := hy.2
    simp [gradient, h.fderiv]
  rw [gradient_formula] at hz
  have h0 : g₁ y = 0 := by simpa [W] using congrArg (fun z : V => z 0) hz
  have h1 : g₂ y = 0 := by simpa [W] using congrArg (fun z : V => z 1) hz
  have hq := vertical (u := y 0) (t := y 1) h0 h1
  have hp : r y = 0 ∨ 2*y 0-1 = 0 := by
    simp [g₁, hq] at h0
    grind
  have he : y = W (y 0) 0 := by ext i; fin_cases i <;> simp [W,hq]
  rw [he]
  rcases hp with h|h
  · rcases mul_eq_zero.mp (show y 0 * (y 0 - 1) = 0 from h) with h|h
    · simp [h]
    · rw [sub_eq_zero.mp h]; simp
  · rw [show y 0 = 1/2 by linarith]; simp

end SunYuan.ScaledWells
