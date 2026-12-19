/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backtracking to a singular non-root in Algorithm 12.1.1

The primal path is `(-4 u², u)` with `u` halved at each step. The multiplier is
one. With the true multiplier zero the origin satisfies the second-order
sufficient condition. This file checks the merit and every rejected trial.
-/

noncomputable section

namespace LagrangeNewtonExample

/-- The orbit lies on the zero set of this auxiliary variable. -/
def r (q y : ℝ) : ℝ := q + 4 * y^2

def b (y : ℝ) : ℝ := -1 - 2/3*y^2 + y^4
def d (y : ℝ) : ℝ := -1/3 - 8/3*y^2 + y^4

/-- The single equality constraint. -/
def c (q y : ℝ) : ℝ := (1-y^2)*r q y - y^2

/-- Lagrangian with multiplier one. The objective is `ell + c`. -/
def ell (q y : ℝ) : ℝ :=
  4*y^2 + 2*y^4 + b y * r q y + d y * r q y ^ 2 / 2 -
    r q y ^ 3 / 3 - r q y ^ 4 / 4

/-- First partial derivative of `ell`. -/
def normal (q y : ℝ) : ℝ :=
  b y + d y * r q y - r q y ^ 2 - r q y ^ 3

/-- Second component of the gradient, including the derivative of `r`. -/
def lateral (q y : ℝ) : ℝ :=
  8*y + 8*y^3 + (4*y^3 - 4/3*y)*r q y +
    (4*y^3 - 16/3*y)*r q y ^ 2 / 2 + 8*y * normal q y

def merit (q y : ℝ) : ℝ := normal q y ^ 2 + lateral q y ^ 2 + c q y ^ 2

theorem on_path (u : ℝ) :
    merit (-4*u^2) u = 1 + 4/3*u^2 + (u^2)^2 *
      (-5/9 + u^2 * (52/9 + u^2*(131/3 + 64*u^2))) := by
  have h : r (-4*u^2) u = 0 := by unfold r; ring
  unfold merit lateral normal c
  rw [h]
  unfold b
  ring

/-- Quantitative bounds also separate the merits from zero. -/
theorem bounds {u : ℝ} (hu : u^2 ≤ 1/64) :
    1 + 5/4*u^2 ≤ merit (-4*u^2) u ∧ merit (-4*u^2) u ≤ 1 + 4/3*u^2 := by
  rw [on_path]
  have hp : 0 ≤ u^2 := sq_nonneg u
  have ht : u^2 * (52/9 + u^2*(131/3 + 64*u^2)) ≤ 5/9 := by
    calc
      _ ≤ (1/64:ℝ) * (52/9 + 1/64*(131/3 + 64*(1/64))) := by gcongr
      _ ≤ _ := by norm_num
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu hp, hp,
      show 0 ≤ (u^2)^2 * (u^2 * (52/9 + u^2*(131/3 + 64*u^2))) by positivity]
  · exact add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [ht]))

/-- The step of size `u²` passes the merit test for β = 1/2. -/
theorem accepted {u : ℝ} (hu : u^2 ≤ 1/64) :
    merit (-4*(u/2)^2) (u/2) ≤ (1-1/2*u^2) * merit (-4*u^2) u := by
  have hv : (u/2)^2 ≤ 1/64 := by linarith
  have hh := mul_le_mul_of_nonneg_left (bounds hu).1
      (show 0 ≤ 1 - 1/2 * u^2 by linarith)
  linarith only [(bounds hv).2, hh, mul_le_mul_of_nonneg_left hu (sq_nonneg u), sq_nonneg u]

/-- Large trials incur a penalty in the normal component alone. -/
theorem away {q y t : ℝ} (ht : 0 ≤ t) (hr : 3*t ≤ r q y)
    (hy : y^2 ≤ r q y) : 1 + 2*t ≤ merit q y := by
  have h : 0 ≤ r q y := le_trans (sq_nonneg _) hy
  have he : y^4 ≤ r q y ^ 2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg y) hy 2
  have hg : normal q y ≤ -(1+t) := by
    unfold normal b d
    linarith only [hr, he, mul_le_mul_of_nonneg_right he h, sq_nonneg y,
      mul_nonneg (sq_nonneg y) h]
  unfold merit
  linarith only [pow_le_pow_left₀ (show 0 ≤ 1+t by positivity) (le_neg.mpr hg) 2,
    sq_nonneg t, sq_nonneg (lateral q y), sq_nonneg (c q y)]

/-- Every earlier trial in the quartering schedule fails the merit test. -/
theorem rejected {u t : ℝ} (hu : 0 < u) (hs : u^2 ≤ 1/64) (ht : 4*u^2 ≤ t) :
    (1-1/2*t) * merit (-4*u^2) u < merit (-4*u^2+3*t) (u-t/(2*u)) := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have he : r (-4*u^2+3*t) (u-t/(2*u)) = t^2 / u^2 - t := by
    unfold r
    field_simp
    ring
  have hr : 3*t ≤ r (-4*u^2+3*t) (u-t/(2*u)) := by
    rw [he, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht hp.le]
  have hy : (u-t/(2*u))^2 ≤ r (-4*u^2+3*t) (u-t/(2*u)) := by
    unfold r
    linarith only [ht, hp, sq_nonneg (u-t/(2*u))]
  apply lt_of_lt_of_le _ (away hp.le hr hy)
  obtain ⟨hl, hh⟩ := bounds hs
  have h0 : 0 ≤ merit (-4*u^2) u := by linarith [sq_nonneg u]
  linarith only [hh, ht, hp, mul_nonneg hp.le h0]

end LagrangeNewtonExample
