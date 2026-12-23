/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing the cubic model equation to a normalized scalar update
-/

noncomputable section

namespace AcceleratedCubic.Excursion

/-- Components divided by the transverse amplitude. The Hessian and
the model displacement have degree one, gradients have degree two. -/
structure Model (α t d x p c k e z : ℝ) : Prop where
  amplitude : 0 < t
  input : 0.96 ≤ α ∧ α ≤ 2.2
  norm_nonneg : 0 ≤ d
  norm : d^2 = x^2 + p^2
  horizontal : d * |x| ≤ 0.000000000001 + 0.0000000001 * |p|
  curvature : |c-1| ≤ 0.00000001
  slope : |k-0.96*α| ≤ 0.0000000001
  residual : |e| ≤ 0.0000000001*(1+|x|)
  stationarity : c*z = (k+d)*p - 0.48*α^2 + e
  displacement : p = α - t*z

namespace Model

variable {α t d x p c k e z : ℝ} (h : Model α t d x p c k e z)

include h

theorem side : |x| ≤ 0.000002 := by
  have hx : |x| ≤ d := by
    apply le_of_sq_le_sq _ h.norm_nonneg
    rw [sq_abs,h.norm]
    linarith only [sq_nonneg p]
  have hp : |p| ≤ d := by
    apply le_of_sq_le_sq _ h.norm_nonneg
    rw [sq_abs,h.norm]
    linarith only [sq_nonneg x]
  by_contra! h'
  linarith only [h.horizontal,hp,hx,h',mul_le_mul_of_nonneg_left h'.le h.norm_nonneg]

theorem tiny : |e| ≤ 0.000000001 := by
  linarith only [h.residual,h.side]

theorem sign : 0 ≤ p := by
  have hk : 0 ≤ k+d := by linarith only [h.norm_nonneg,(abs_le.mp h.slope).1,h.input.1]
  have hc : 0 < c := by linarith only [(abs_le.mp h.curvature).1]
  by_contra! h'
  have hz : 0 < z := by
    by_contra! hz
    linarith only [h',h.input.1,h.displacement,mul_nonpos_of_nonneg_of_nonpos h.amplitude.le hz]
  linarith only [mul_pos hc hz,h.stationarity,(abs_le.mp h.tiny).2,
    mul_nonpos_of_nonneg_of_nonpos hk h'.le,pow_le_pow_left₀ (by norm_num) h.input.1 2]

theorem z_nonneg : 0 ≤ z := by
  have hk : 0 ≤ k+d := by linarith only [h.norm_nonneg,(abs_le.mp h.slope).1,h.input.1]
  have hc : 0 < c := by linarith only [(abs_le.mp h.curvature).1]
  by_contra! hz
  have hp : α ≤ p := by
    linarith only [h.displacement,mul_nonpos_of_nonneg_of_nonpos h.amplitude.le hz.le]
  have ha : 0 ≤ α := by linarith only [h.input.1]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hc.le hz.le,h.stationarity,(abs_le.mp h.tiny).1,
    mul_le_mul_of_nonneg_left hp hk,mul_nonneg h.norm_nonneg ha,
    mul_le_mul_of_nonneg_right (abs_le.mp h.slope).1 ha,h.input.2,
    pow_le_pow_left₀ (by norm_num) h.input.1 2]

theorem p_le : p ≤ 2.2 := by
  linarith only [h.displacement,h.input.2,mul_nonneg h.amplitude.le h.z_nonneg]

theorem length : p ≤ d ∧ d ≤ p+0.000002 := by
  refine ⟨le_of_sq_le_sq ?_ h.norm_nonneg,le_of_sq_le_sq ?_ (by have := h.sign; positivity)⟩
  · linarith only [h.norm,sq_nonneg x]
  have hx := pow_le_pow_left₀ (abs_nonneg x) h.side 2
  rw [sq_abs] at hx
  linarith only [hx,h.norm,h.sign]

theorem side_tight : |x| ≤ 0.000000001 := by
  by_cases hd : 0.002 ≤ d
  · by_contra! hx
    linarith only [h.horizontal,h.length.1,hd,abs_of_nonneg h.sign,
      mul_le_mul_of_nonneg_left hx.le h.norm_nonneg]
  have hp : 0.9 < p := by
    by_contra! hp
    have hz := h.z_nonneg
    have hk : k ≤ 2.2 := by linarith only [(abs_le.mp h.slope).2,h.input.2]
    linarith only [h.stationarity,(abs_le.mp h.tiny).2,h.length.1,hd,
      mul_le_mul_of_nonneg_right hk h.sign,
      mul_le_mul_of_nonneg_right (le_of_not_ge hd) h.sign,
      mul_le_mul_of_nonneg_right (abs_le.mp h.curvature).1 hz,hz,
      pow_le_pow_left₀ (by norm_num) h.input.1 2]
  linarith only [hp,h.length.1,hd]

theorem z_le : z ≤ 20 := by
  have hk : k+d ≤ 4.4 := by
    linarith only [h.length.2,h.p_le,(abs_le.mp h.slope).2,h.input.2]
  linarith only [h.stationarity,
    mul_le_mul_of_nonneg_right (abs_le.mp h.curvature).1 h.z_nonneg,
    mul_le_mul_of_nonneg_right hk h.sign,h.p_le,sq_nonneg α,(abs_le.mp h.tiny).2]

theorem error : |poly α t z| ≤ 0.00001 := by
  have he : |1.48*α^2 - 2.96*α*(α-p)+(α-p)^2-z| ≤ 0.00001 := by
    have hc := mul_le_mul_of_nonneg_right (abs_le.mp h.curvature).1 h.z_nonneg
    have hc' := mul_le_mul_of_nonneg_right (abs_le.mp h.curvature).2 h.z_nonneg
    have hk := mul_le_mul_of_nonneg_right (abs_le.mp h.slope).1 h.sign
    have hk' := mul_le_mul_of_nonneg_right (abs_le.mp h.slope).2 h.sign
    have hd := mul_le_mul_of_nonneg_right h.length.1 h.sign
    have hd' := mul_le_mul_of_nonneg_right h.length.2 h.sign
    rw [abs_le]
    constructor <;> linarith only [hc,hc',hk,hk',hd,hd',h.z_le,h.p_le,
      h.stationarity,(abs_le.mp h.tiny).1,(abs_le.mp h.tiny).2]
  rw [h.displacement] at he
  unfold poly
  convert he using 2
  ring

theorem vertical {m g : ℝ} (hg : |g-1| ≤ 0.00000001)
    (hm : |m - 1.5*(g*z+0.48*t^2*z^2)| ≤ 0.000000001) :
    Vertical t α z m := by
  refine ⟨⟨h.z_nonneg,h.z_le⟩,h.error,?_⟩
  rw [abs_le]
  constructor <;> linarith only [h.z_le,(abs_le.mp hm).1,(abs_le.mp hm).2,
    mul_le_mul_of_nonneg_right (abs_le.mp hg).1 h.z_nonneg,
    mul_le_mul_of_nonneg_right (abs_le.mp hg).2 h.z_nonneg]

end Model

end AcceleratedCubic.Excursion
