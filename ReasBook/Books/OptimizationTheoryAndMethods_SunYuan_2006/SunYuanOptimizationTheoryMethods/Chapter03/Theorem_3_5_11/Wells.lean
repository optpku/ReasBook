/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Common

/-!
# A polynomial with two isolated wells of equal value

For the unit-direction case of Sun–Yuan 3.5.11, the two wells are a
unit distance apart. Along each vertical axis through a well the horizontal
Hessian eigenvalue is strictly negative except at the minimum.
-/

noncomputable section

namespace SunYuan.WolfeWells

open Module.End
local notation "V" => EuclideanSpace ℝ (Fin 2)

def W (a b : ℝ) : V := WithLp.toLp 2 ![a,b]

def r (x : V) : ℝ := x 0 * (x 0 - 1)

def f (x : V) : ℝ := (r x ^ 4 + (1 + (1 - r x ^ 2)^2) * (x 1)^2) * (8:ℝ)⁻¹

theorem smooth : ContDiff ℝ 2 f := by
  have hp : ContDiff ℝ 2 (fun x : V => x 0) := (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff
  have hq : ContDiff ℝ 2 (fun x : V => x 1) := (EuclideanSpace.proj 1 : V →L[ℝ] ℝ).contDiff
  have hr : ContDiff ℝ 2 r := hp.mul (hp.sub contDiff_const)
  exact ((hr.pow 4).add ((contDiff_const.add
    ((contDiff_const.sub (hr.pow 2)).pow 2)).mul (hq.pow 2))).mul contDiff_const

theorem compact (w : V) : IsCompact (negativeCurvatureLevelSet Set.univ f w) := by
  have closed : IsClosed (negativeCurvatureLevelSet Set.univ f w) :=
    isClosed_univ.inter (isClosed_Iic.preimage smooth.continuous)
  apply (isCompact_closedBall (0 : V) (Real.sqrt (16*f w+4))).of_isClosed_subset closed
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hs : r x ^ 4 + (x 1)^2 ≤ 8 * f w := by
    have hh : f x ≤ f w := hx.2
    unfold f at hh ⊢
    linarith only [hh, mul_nonneg (sq_nonneg (1-r x^2)) (sq_nonneg (x 1))]
  have h₁ : (x 0)^2 ≤ 2 * r x + 1 := by unfold r; linarith [sq_nonneg (x 0 - 1)]
  linarith only [h₁, hs, sq_nonneg (r x - 1), sq_nonneg (r x ^ 2 - 1), sq_nonneg (x 1),
    sq_nonneg (r x ^ 2)]

def g₁ (x : V) : ℝ := r x * (2*x 0 - 1) * (r x ^ 2 - (1-r x ^ 2) * (x 1)^2) * (2:ℝ)⁻¹
def g₂ (x : V) : ℝ := (1 + (1-r x ^ 2)^2) * x 1 * (4:ℝ)⁻¹

theorem gradient_formula (x : V) :
    gradient f x = g₁ x • W 1 0 + g₂ x • W 0 1 := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let q : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp := p.hasFDerivAt (x := x)
  have hq := q.hasFDerivAt (x := x)
  have hr := hp.mul (hp.sub_const 1)
  have hh := ((hr.pow 4).add (((((hr.pow 2).const_sub 1).pow 2).const_add 1).mul
    (hq.pow 2))).mul_const ((8:ℝ)⁻¹)
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hh using 1
  ext y
  simp [g₁, g₂, r, p, q, W, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two]
  ring

theorem finite (w : V) :
    Set.Finite (negativeCurvatureStationaryPointsInLevelSet Set.univ f w) := by
  apply (Set.finite_singleton (W 0 0) |>.insert (W 1 0) |>.insert (W (1/2) 0)).subset
  intro x hx
  have hz : gradient f x = 0 := by
    have h : HasFDerivAt f 0 x := hx.2
    simp [gradient, h.fderiv]
  rw [gradient_formula] at hz
  have h0 := congrArg (fun y : V => y 0) hz
  have h1 := congrArg (fun y : V => y 1) hz
  simp [W, g₁, g₂] at h0 h1
  have hq : x 1 = 0 := by
    have hp : 1 + (1-r x ^ 2)^2 ≠ 0 := by positivity
    grind
  have hp : r x = 0 ∨ 2*x 0-1 = 0 := by
    simp [hq] at h0
    grind
  have he : x = W (x 0) 0 := by ext i; fin_cases i <;> simp [W,hq]
  rw [he]
  rcases hp with h | h
  · rcases mul_eq_zero.mp (show x 0 * (x 0 - 1) = 0 from h) with h|h
    · simp [h]
    · rw [sub_eq_zero.mp h]; simp
  · rw [show x 0 = 1/2 by linarith]; simp

theorem hessian (a b : ℝ) (ha : a * (a-1) = 0) (v : V) :
    hessianAt f (W a b) v = W (-(b^2)/2 * v 0) (1/2 * v 1) := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let q : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  let x := W a b
  have hp := p.hasFDerivAt (x := x)
  have hq := q.hasFDerivAt (x := x)
  have hr := hp.mul (hp.sub_const 1)
  have ha₁ := ((hr.mul ((hp.const_mul 2).sub_const 1)).mul
    ((hr.pow 2).sub (((hr.pow 2).const_sub 1).mul (hq.pow 2)))).mul_const ((2:ℝ)⁻¹)
  have ha₂ := (((((hr.pow 2).const_sub 1).pow 2).const_add 1).mul hq).mul_const ((4:ℝ)⁻¹)
  have hh := (ha₁.smul_const (W 1 0)).add (ha₂.smul_const (W 0 1))
  change fderiv ℝ (gradient f) x v = _
  rw [show gradient f = _ from funext gradient_formula]
  erw [hh.fderiv]
  ext i
  rcases mul_eq_zero.mp ha with ha|ha
  · subst a
    fin_cases i <;> simp [p,q,x,W] <;> ring
  · have ha' : a = 1 := sub_eq_zero.mp ha
    subst a
    fin_cases i <;> simp [p,q,x,W] <;> ring

end SunYuan.WolfeWells
