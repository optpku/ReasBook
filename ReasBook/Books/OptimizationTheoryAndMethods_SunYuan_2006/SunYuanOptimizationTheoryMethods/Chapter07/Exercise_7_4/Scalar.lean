/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A scalar Gauss–Newton iteration of order three halves -/

noncomputable section

namespace HolderLM

def h (x : ℝ) : ℝ := 1-2/5*x^(5/2 : ℝ)

def u (x : ℝ) : ℝ := x^(3/2 : ℝ)

def nextX (x : ℝ) : ℝ := u x * (h x + x*u x) / (1+u x^2)

theorem deriv_h (x : ℝ) : HasDerivAt h (-u x) x := by
  have hx := Real.hasDerivAt_rpow_const (x := x) (p := 5/2) (Or.inr (by norm_num))
  refine ((hx.const_mul (2/5)).const_sub 1).congr_deriv ?_
  norm_num [u]
  ring

theorem deriv_u_zero : HasDerivAt u 0 0 := by
  have hd := Real.hasDerivAt_rpow_const (x := 0) (p := 3/2) (Or.inr (by norm_num))
  norm_num [Real.zero_rpow] at hd
  exact hd

theorem smooth_h : ContDiff ℝ 2 h :=
  contDiff_const.sub (contDiff_const.mul (Real.contDiff_rpow_const_of_le (n := 2) (by norm_num)))

@[simp] theorem h_zero : h 0 = 1 := by norm_num [h,Real.zero_rpow]
@[simp] theorem u_zero : u 0 = 0 := by norm_num [u,Real.zero_rpow]

theorem normal (x : ℝ) :
    x-u x*h x + (1+u x^2)*(nextX x - x) = 0 := by
  have hu : (1+u x^2)*nextX x = u x * (h x+x*u x) := mul_div_cancel₀ _ (by positivity)
  linarith only [hu]

structure Small (x : ℝ) : Prop where
  pos : 0 < x
  le : x ≤ 1/64

namespace Small

variable {x : ℝ} (a : Small x)

include a

theorem root : u x = x * √x := by
  rw [u, Real.sqrt_eq_rpow]
  rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add a.pos, Real.rpow_one]

theorem vec : h x = 1-2/5*(x*u x) := by
  rw [h, u, show (5/2:ℝ) = 1+3/2 by norm_num, Real.rpow_add a.pos, Real.rpow_one]

theorem upos : 0 < u x := by rw [a.root]; exact mul_pos a.pos (Real.sqrt_pos.2 a.pos)

theorem upper : u x ≤ x/8 := by
  have hs : √x ≤ 1/8 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [a.le]⟩)
  rw [a.root]
  linarith only [mul_le_mul_of_nonneg_left hs a.pos.le]

theorem product : 0 ≤ x*u x ∧ x*u x ≤ x^2/8 ∧ x*u x ≤ 1 := by
  have hi := mul_le_mul_of_nonneg_left a.upper a.pos.le
  have hx : x^2 ≤ 1 := by nlinarith [a.le, a.pos]
  exact ⟨(mul_pos a.pos a.upos).le, by linarith, by linarith⟩

theorem h_bound : 1-x^2/10 ≤ h x^2 ∧ h x^2 ≤ 1 := by
  rw [a.vec]
  obtain ⟨hl,hm,hu⟩ := a.product
  constructor <;> nlinarith [sq_nonneg (x*u x)]

theorem curv : 1 ≤ 1+u x^2 ∧ 1+u x^2 ≤ 2 := by
  constructor <;> nlinarith [a.upos, a.upper, a.le]

theorem next_bounds : u x/2 ≤ nextX x ∧ nextX x ≤ 2*u x := by
  have hv : 1 ≤ h x + x*u x ∧ h x + x*u x ≤ 2 := by
    rw [a.vec]
    constructor <;> linarith [a.product.1, a.product.2.2]
  rw [nextX, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hv.1 a.upos.le,
    mul_le_mul_of_nonneg_left hv.2 a.upos.le, mul_le_mul_of_nonneg_left a.curv.1 a.upos.le,
    mul_le_mul_of_nonneg_left a.curv.2 a.upos.le]

theorem shrink : nextX x ≤ x/4 := by linarith only [a.upper, a.next_bounds.2]

theorem next : Small (nextX x) :=
  ⟨by linarith only [a.upos,a.next_bounds.1],by linarith only [a.le,a.shrink]⟩

theorem pred :
    0 < 1/2*(1+u x^2)*(nextX x-x)^2 ∧ 1/2*(1+u x^2)*(nextX x-x)^2 ≤ x^2 := by
  have hn : nextX x-x ≠ 0 := by linarith only [a.shrink,a.pos]
  have hs : (nextX x-x)^2 ≤ x^2 := by nlinarith [a.next.pos,a.shrink]
  refine ⟨by positivity, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right a.curv.2 (sq_nonneg (nextX x-x)),hs]

theorem accept :
    1/4*(1/2*(1+u x^2)*(nextX x-x)^2) ≤
      1/2*(x^2+h x^2) - 1/2*(nextX x^2 + h (nextX x)^2) := by
  have hs : nextX x^2 ≤ (x/4)^2 :=
    pow_le_pow_left₀ a.next.pos.le a.shrink _
  linarith only [a.h_bound.1,a.next.h_bound.2,hs,a.pred.2,sq_nonneg x]

end Small

def iter : ℕ → ℝ := Nat.rec (1/64) (fun _ x => nextX x)

theorem iter_succ (k : ℕ) : iter (k+1) = nextX (iter k) := rfl

theorem iter_small (k : ℕ) : Small (iter k) := by
  induction k with
  | zero => constructor <;> norm_num [iter]
  | succ k ih => exact ih.next

end HolderLM
