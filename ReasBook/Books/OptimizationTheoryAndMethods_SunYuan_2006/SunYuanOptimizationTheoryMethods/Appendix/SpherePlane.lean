/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data
import Mathlib.Analysis.Real.Sqrt

/-!
# Problem 2.4 (Hock–Schittkowski 63)

The rounded vector misses the equality constraints. Eliminate the third
coordinate, enclose the feasible arc in a pair of cones in translated
coordinates, and certify the global value to an interval of width 10⁻¹⁰.
-/

noncomputable section

namespace SunYuan.TestFunctions

attribute [local simp] Matrix.cons_val_two

def p24 : Problem 3 :=
  ⟨fun x => 1000 - x 0^2 - 2*x 1^2 - x 2^2 - x 0*x 1 - x 0*x 2,
    {x | 8*x 0+14*x 1+7*x 2=56 ∧ x 0^2+x 1^2+x 2^2=25 ∧ ∀ i, 0 ≤ x i},
    !₂[2,2,2], !₂[3.512118414,0.2169881741,3.552174034]⟩

theorem p24_start : p24.f p24.start = 976 := by norm_num [p24]
theorem p24_reported : p24.reported ∉ p24.feasible := by norm_num [p24]

namespace SpherePlane

private theorem vertical {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : 8*a+14*b+7*c=56) (hs : a^2+b^2+c^2=25) : b ≤ 2 := by
  have ht : b ≤ 4 := by linarith
  have hx : (8-2*b)^2 ≥ a^2+c^2 := by
    rw [show 8-2*b = 8/7*a+c by linarith]
    linarith only [sq_nonneg a,mul_nonneg ha hc]
  by_contra! hb
  linarith only [hs,hx,hb,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hb.le)]

private def u (d e : ℝ) := 3.51212134187472 + d - 0.61*e
private def v (e : ℝ) := 0.21698794151522 + e
private def w (d e : ℝ) := 8 - 8/7*u d e - 2*v e

private theorem cone {d e : ℝ} (he : e ≤ 1.8)
    (hs : (u d e)^2+(v e)^2+(w d e)^2=25) :
    0.36*e^2 ≤ d^2 + 0.00000000000001 := by
  unfold w u v at hs
  by_cases h : 0.36*e^2 ≤ d^2
  · linarith
  have hd : d^2 < 0.36*e^2 := lt_of_not_ge h
  rcases le_total 0 e with hp|hp
  · have hl : 0 ≤ d + 0.6*e := by
      by_contra! hn
      linarith only [hd, mul_nonneg (neg_nonneg.mpr hn.le)
        (show 0 ≤ -d+0.6*e by linarith)]
    have hh : e ≤ 0.000000000001 := by
      linarith only [hs, hd, hl, sq_nonneg (d-e), mul_nonneg hp (sub_nonneg.mpr he)]
    linarith only [pow_le_pow_left₀ hp hh 2,sq_nonneg d]
  · have hl : d ≤ -0.6*e := by
      by_contra! hn
      linarith only [hd, mul_nonneg (sub_nonneg.mpr hn.le)
        (show 0 ≤ d-0.6*e by linarith)]
    have hh : -e ≤ 0.000000000001 := by
      linarith only [hs,hl,sq_nonneg (d+e),sq_nonneg d,sq_nonneg e]
    linarith only [pow_le_pow_left₀ (neg_nonneg.mpr hp) hh 2,sq_nonneg d]

private theorem bound {d e : ℝ} (hd' : d ≤ 5) (he' : e ≤ 1.8)
    (hs : (u d e)^2+(v e)^2+(w d e)^2=25) :
    961.7151721300 ≤ 975 - v e ^ 2 - u d e * (v e + w d e) := by
  have hc := cone he' hs
  have hmu := congrArg (fun t => 0.22346356048441 * (t - 25)) hs
  unfold w u v at hmu ⊢
  linarith only [hd',he',hmu,hc,sq_nonneg d,sq_nonneg e,sq_nonneg (d-e),sq_nonneg (d+e)]

theorem lower (x : X 3) (h : x ∈ p24.feasible) : 961.7151721300 ≤ p24.f x := by
  obtain ⟨hp,hs,hx⟩ := h
  have hb := vertical (hx 0) (hx 2) hp hs
  let e := x 1 - 0.21698794151522
  let d := x 0 - 3.51212134187472 + 0.61*e
  have hu : u d e = x 0 := by unfold u d; ring
  have hv : v e = x 1 := by unfold v e; ring
  have hw : w d e = x 2 := by rw [w,hu,hv]; linarith
  have hq := bound (d := d) (e := e)
    (by unfold d e; linarith [hx 1,hx 2])
    (by unfold e; linarith) (by rwa [hu,hv,hw])
  rw [hu,hv,hw] at hq
  simp only [p24]
  linarith only [hs,hq]

private def y : ℝ := 0.21698794151522
private def c : ℝ := 56 - 14*y
private def z : ℝ := Real.sqrt (113*(25-y^2)-c^2)

def witness : X 3 := !₂[(8*c-7*z)/113,y,(7*c+8*z)/113]

private theorem zsq : z^2 = 113*(25-y^2)-c^2 := Real.sq_sqrt (by norm_num [c,y])

private theorem z_bounds : 3.8325198454925 ≤ z ∧ z ≤ 3.8325198454926 := by
  have h := zsq
  unfold c y at h
  have hn : 0 ≤ z := Real.sqrt_nonneg _
  constructor
  · rw [← sq_le_sq₀ (by norm_num) hn]
    linarith
  rw [← sq_le_sq₀ hn (by norm_num)]
  linarith

theorem upper : witness ∈ p24.feasible ∧ p24.f witness ≤ 961.7151721301 := by
  obtain ⟨hl,hu⟩ := z_bounds
  have h := zsq
  unfold c y at h
  norm_num [p24,witness,c,y]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · linarith
  · linarith
  · intro i
    fin_cases i <;> norm_num <;> linarith
  · linarith

end SpherePlane

theorem p24_bracket : p24.Bracket 961.7151721300 961.7151721301 :=
  ⟨SpherePlane.lower, SpherePlane.witness, SpherePlane.upper⟩

end SunYuan.TestFunctions
