/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data
import Mathlib.Analysis.Real.Sqrt

/-!
# Problem 2.13 (Hock–Schittkowski 108)

After translating two vertices the area is a difference of cross products.
Two weighted sum-of-squares bounds give the exact optimum using just six
of the distance constraints.
-/

noncomputable section

namespace SunYuan.TestFunctions

open Real

namespace Area

theorem bound {a b c d e f g h : ℝ}
    (ha : a^2+b^2 ≤ 1) (hc : c^2+d^2 ≤ 1) (he : e^2+f^2 ≤ 1) (hg : g^2+h^2 ≤ 1)
    (hag : (a-g)^2+(b-h)^2 ≤ 1) (hce : (c-e)^2+(d-f)^2 ≤ 1) :
    a*d-b*c+e*h-f*g ≤ √3 := by
  let r : ℝ := √3
  have hr : r^2 = 3 := sq_sqrt (by norm_num)
  have key (x y u v : ℝ) : 2*r*(x*v-y*u) ≤ x^2+y^2 + 3*(u^2+v^2) := by
    have hx := sq_nonneg (x-r*v)
    have hy := sq_nonneg (y+r*u)
    rw [sub_sq, mul_pow r, hr] at hx
    rw [add_sq, mul_pow r, hr] at hy
    linarith only [hx,hy]
  have hr' : 0 < r := by unfold r; positivity
  apply le_of_mul_le_mul_left _ hr'
  change r * _ ≤ r*r
  linarith only [key (a+g) (b+h) (c-e) (d-f),key (c+e) (d+f) (g-a) (h-b),
    ha,hc,he,hg,hag,hce,hr]

def objective (x : X 9) := -0.5*(x 0*x 3-x 1*x 2+x 2*x 8-x 4*x 8+x 4*x 7-x 5*x 6)

def feasible (x : X 9) : Prop :=
  x 2^2+x 3^2 ≤ 1 ∧ x 4^2+x 5^2 ≤ 1 ∧ x 8^2 ≤ 1 ∧ x 0^2+(x 1-x 8)^2 ≤ 1 ∧
  (x 0-x 4)^2+(x 1-x 5)^2 ≤ 1 ∧ (x 0-x 6)^2+(x 1-x 7)^2 ≤ 1 ∧
  (x 2-x 4)^2+(x 3-x 5)^2 ≤ 1 ∧ (x 2-x 6)^2+(x 3-x 7)^2 ≤ 1 ∧
  x 6^2+(x 7-x 8)^2 ≤ 1 ∧ 0 ≤ x 0*x 3-x 1*x 2 ∧ 0 ≤ x 2*x 8 ∧
  0 ≤ -(x 4)*x 8 ∧ 0 ≤ x 4*x 7-x 5*x 6 ∧ 0 ≤ x 8

def exactPoint : X 9 := !₂[1,0,1/2,√3/2,1,0,1/2,√3/2,0]

theorem global {x : X 9} (hx : feasible x) : -(√3)/2 ≤ objective x := by
  obtain ⟨hc,he,_,ha,_,hag,hce,_,hg,_⟩ := hx
  have h := bound ha hc he hg (by simpa [sub_sub_sub_cancel_right] using hag) hce
  unfold objective
  linarith only [h]

end Area

open Area

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  val_five val_six val_seven val_eight val_nine

def p213 : Problem 9 :=
  ⟨objective, {x | feasible x}, fill 9 1,
   !₂[0.8841292,0.4672425,0.03742076,0.9992996,0.8841292,0.4672424,
     0.03742076,0.9992996,0.000000000000000000026]⟩

theorem p213_start : p213.f p213.start = 0 := by norm_num [p213,objective]

theorem p213_reported : p213.reported ∉ p213.feasible := by
  norm_num [p213,feasible]

theorem p213_exact : exactPoint ∈ p213.feasible ∧ p213.f exactPoint = -(√3)/2 ∧
    IsMinOn p213.f p213.feasible exactPoint := by
  have hr : (√3)^2 = 3 := sq_sqrt (by norm_num)
  have hn : 0 ≤ √3 := sqrt_nonneg _
  have h : p213.f exactPoint = -(√3)/2 := by norm_num [p213,objective,exactPoint]; ring
  refine ⟨?_, h, fun y hy => h.le.trans (Area.global hy)⟩
  norm_num [p213,feasible,exactPoint,div_pow,hr]
  linarith

theorem p213_bracket : p213.Bracket (-(√3)/2) (-(√3)/2) :=
  ⟨fun _ h => Area.global h,exactPoint,p213_exact.1,p213_exact.2.1.le⟩

end SunYuan.TestFunctions
