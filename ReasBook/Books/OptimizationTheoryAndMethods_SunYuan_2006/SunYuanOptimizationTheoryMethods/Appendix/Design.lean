/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.ExpBounds
import Mathlib.Tactic.FieldSimp

/-!
# Problem 2.3 (Hock–Schittkowski 59), polynomial reduction

The polynomial as printed is increasing in the first coordinate. On the
hyperbola xy = 700, clear the positive denominator to obtain a degree-nine
polynomial. Divide twice at a rational near its minimum, shifting the
quotient to the left endpoint of the interval.
-/

noncomputable section

namespace SunYuan.TestFunctions

namespace Design

open Real

def a (y : ℝ) := 3.8112 - 0.030234*y - 0.0003405*y^2 + 0.0000016638*y^3
def b (y : ℝ) := 0.00128134*y + 0.0000052375*y^2
def c (y : ℝ) := 0.0020567 - 0.000035256*y + 0.000000063*y^2 - 0.0000000007*y^3
def d (y : ℝ) := -0.000010345 + 0.0000002266*y

def poly (x y : ℝ) :=
  -75.196 + 6.8306*y - 0.25645*y^2 + 0.0034604*y^3 - 0.000013514*y^4 +
    a y*x + b y*x^2 + c y*x^3 + d y*x^4

def objective (x y : ℝ) := poly x y + 28.106/(y+1) + 2.8673*exp (0.0005*x*y)

theorem pair {A B u v : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ A + 150*B)
    (hv : 0 ≤ v) (hu : v ≤ 150*u) : 0 ≤ A*u + B*v := by
  linarith only [mul_nonneg ha (sub_nonneg.mpr hu), mul_nonneg hb hv]

theorem poly_mono {u x y : ℝ} (hu : 0 ≤ u) (h : u ≤ x) (hx : x ≤ 75)
    (hy : 0 ≤ y) (hz : y ≤ 65) : poly u y ≤ poly x y := by
  have hx' := hu.trans h
  have h₂ := pow_le_pow_left₀ hu h 2
  have h₃ := pow_le_pow_left₀ hu h 3
  have h₄ := pow_le_pow_left₀ hu h 4
  have hs : 0 ≤ 150-x-u := by linarith
  have h₃' : x^3-u^3 ≤ 150*(x^2-u^2) := by
    linarith only [mul_nonneg hs (sub_nonneg.mpr h₂),
      mul_nonneg (mul_nonneg hu hx') (sub_nonneg.mpr h)]
  have h₄' : x^4-u^4 ≤ 150*(x^3-u^3) := by
    linarith only [mul_nonneg hs (sub_nonneg.mpr h₃),
      mul_nonneg (mul_nonneg hu hx') (sub_nonneg.mpr h₂)]
  let k := 0.0016-0.000024*y
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have ha : 0 ≤ a y := by
    unfold a
    linarith only [hz,pow_nonneg hy 3,pow_le_pow_left₀ hy hz 2]
  have hb : 0 ≤ b y := by unfold b; positivity
  have hc : 0 ≤ b y + 150*(c y-k) := by
    dsimp [b,c,k]
    linarith only [hz,sq_nonneg y,mul_le_mul_of_nonneg_left hz (sq_nonneg y)]
  have hd : 0 ≤ k + 150*d y := by dsimp [k,d]; linarith
  unfold poly
  linarith only [mul_nonneg ha (sub_nonneg.mpr h),pair hb hc (sub_nonneg.mpr h₃) h₃',
    pair hk hd (sub_nonneg.mpr h₄) h₄']

theorem monotone {u x y : ℝ} (hu : 0 ≤ u) (h : u ≤ x) (hx : x ≤ 75)
    (hy : 0 ≤ y) (hz : y ≤ 65) : objective u y ≤ objective x y := by
  have he : exp (0.0005*u*y) ≤ exp (0.0005*x*y) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hy)
  unfold objective
  linarith only [poly_mono hu h hx hy hz,he]

def quotient (z : ℝ) :=
  24028.89666192005152807727411395744247116363005660798686662362405621648 +
  8714.636956634734047020225976086811619176465339760027926686122*z^1 +
  1131.3163677280600830245460300983452072689904158624716*z^2 +
  77.1649210970969378592817998218000672620363*z^3 +
  3.483193813501920007699654536693064*z^4 +
  0.0888684518059753758767218*z^5 +
  (0.00107052537004292 -0.000013514*z)*z^6

def remainder (u : ℝ) :=
  0.004548540306883902882348675643064497023164276959235446186388394933928697654137026
    -0.4264630951794372519918566066233592123525650567445042788155609862468130906*u

theorem polynomial_cert {y : ℝ} (hy : 9 ≤ y) (hz : y ≤ 65) :
    0 ≤ remainder (y-56.42217811) + quotient (y-9)*(y-56.42217811)^2 := by
  have hv : 20000 ≤ quotient (y-9) := by
    have hp : 0 ≤ y-9 := by linarith
    have hq : 0 ≤ 0.00107052537004292 -0.000013514*(y-9) := by linarith
    unfold quotient
    rw [← sub_nonneg,add_sub_right_comm,add_sub_right_comm,add_sub_right_comm,
      add_sub_right_comm,add_sub_right_comm,add_sub_right_comm]
    positivity
  have hl (u : ℝ) : 0 ≤ remainder u + 20000*u^2 := by
    unfold remainder
    linarith only [sq_nonneg (200*u -0.4264630951794372519918566066233592123525650567445042788155609862468130906/200)]
  linarith only [hl (y-56.42217811),mul_le_mul_of_nonneg_right hv (sq_nonneg (y-56.42217811))]

set_option maxHeartbeats 1500000 in
theorem identity {y : ℝ} (hy : 0 < y) :
    (poly (700/y) y + 28.106/(y+1) + 2.8673*1.419067548593255 - 13.35670821326) *
      (y^4*(y+1)) = remainder (y-56.42217811) + quotient (y-9)*(y-56.42217811)^2 := by
  unfold poly a b c d remainder quotient
  have hh : 0 < y+1 := by positivity
  field_simp
  ring

end Design

end SunYuan.TestFunctions
