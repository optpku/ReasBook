/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionStrip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A smooth convex profile with two localized perturbations
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open Real

def h : ℝ := 1e-2000
def D : ℝ := 1e1940
def W : ℝ := 1e450
def R : ℝ := 1e15
def lam : ℝ := 1e80*h
def μ : ℝ := lam-1000*h
def a : ℝ := 1e14*lam
def b : ℝ := 1e12*h

theorem size : Size D h := by
  constructor <;> norm_num [D,h]

theorem hpos : 0 < h := size.pos

theorem hval : h ≤ 1e-2000 := by unfold h; exact le_rfl

theorem Wpos : 0 < W := by norm_num [W]
theorem Rpos : 0 < R := by norm_num [R]
theorem lampos : 0 < lam := by have := hpos; unfold lam; positivity
theorem mupos : 0 < μ := by unfold μ lam; linarith only [hpos]
theorem mule : μ ≤ lam := by unfold μ; linarith only [hpos]
theorem lamval : lam ≤ 1e-1920 := by unfold lam; linarith only [hval]
theorem apos : 0 < a := by have := lampos; unfold a; positivity
theorem bpos : 0 < b := by have := hpos; unfold b; positivity

/-- The vertical curvature along the axis, except that the radial
function has been rounded off at the origin. -/
def radius (x y : ℝ) := √(x^2+y^2)
def capValue (r : ℝ) :=
  if r ≤ R then R/3+r^2/R-r^3/(3*R^2) else r
def capGrad (r : ℝ) :=
  if r ≤ R then 2/R-r/R^2 else 1/r
def capRank (r : ℝ) :=
  if r ≤ R then 1/(r*R^2) else 1/r^3

def px (x y : ℝ) := 1e20*(capGrad (radius x y)*x-1)
def py (x y : ℝ) := 1e20*(capGrad (radius x y)*y)
def pxx (x y : ℝ) := 1e20*(capGrad (radius x y)-capRank (radius x y)*x^2)
def pxy (x y : ℝ) := -1e20*capRank (radius x y)*x*y
def pyy (x y : ℝ) := 1e20*(capGrad (radius x y)-capRank (radius x y)*y^2)

/-- A compactly supported bump and its two derivatives. -/
def p (x : ℝ) := (max (1-x^2) 0)^3
def dp (x : ℝ) := -6*x*(max (1-x^2) 0)^2
def ddp (x : ℝ) := -6*(max (1-x^2) 0)^2+24*x^2*(max (1-x^2) 0)

def wide (x : ℝ) := -μ*p ((x-D)/W)
def dw (x : ℝ) := -μ/W * dp ((x-D)/W)
def ddw (x : ℝ) := -μ/W^2 * ddp ((x-D)/W)
def tiny (x : ℝ) := -1001*h^2*p (2*(x-D))
def dt (x : ℝ) := -2002*h^2*dp (2*(x-D))
def ddt (x : ℝ) := -4004*h^2*ddp (2*(x-D))
def χ (x : ℝ) := base x + wide x

def smooth (y : ℝ) := a^2*(1-cos (y/a))
def ds (y : ℝ) := a*sin (y/a)
def dds (y : ℝ) := cos (y/a)
def oscillation (y : ℝ) := b*sin (y/b)
def do₁ (y : ℝ) := cos (y/b)
def do₂ (y : ℝ) := -sin (y/b)/b

/-- A primitive with triangular second derivative. -/
def hat (m x : ℝ) := ((max (m-x) 0)^3-2*(max (-x) 0)^3+(max (-m-x) 0)^3)/6
def dhat (m x : ℝ) := -((max (m-x) 0)^2-2*(max (-x) 0)^2+(max (-m-x) 0)^2)/2
def ddhat (m x : ℝ) := max (m-|x|) 0

def q (x : ℝ) := 1e26*h^3*(hat 1 (x-D)+W*hat 2 ((x-D)/W))
def dq (x : ℝ) := 1e26*h^3*(dhat 1 (x-D)+dhat 2 ((x-D)/W))
def ddq (x : ℝ) := 1e26*h^3*(ddhat 1 (x-D)+ddhat 2 ((x-D)/W)/W)

/-- The objective in scaled coordinates. -/
def F (x y : ℝ) : ℝ :=
  1e20*(capValue (radius x y)-x) + 0.96/6*|y|^3 + q x +
  wide x*smooth y + tiny x*oscillation y

/-- The two gradient entries and the three independent Hessian entries. -/
def field (x y : ℝ) : Jet where
  gx := px x y + dq x + dw x*smooth y + dt x*oscillation y
  gy := py x y + 0.48*|y| *y + wide x*ds y + tiny x*do₁ y
  xx := pxx x y + ddq x + ddw x*smooth y + ddt x*oscillation y
  xy := pxy x y + dw x*ds y + dt x*do₁ y
  yy := pyy x y + 0.96*|y| + wide x*dds y + tiny x*do₂ y

end Profile

end AcceleratedCubic.Excursion
