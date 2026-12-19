/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_4.Counterexample.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Differentiating the counterexample along a curve -/

noncomputable section

namespace LagrangeNewtonExample

section

variable {q y : ℝ → ℝ} {s v w : ℝ}
  (hq : HasDerivAt q v s) (hy : HasDerivAt y w s)

include hy

theorem db : HasDerivAt (fun t => b (y t)) ((4*y s^3 - 4/3*y s)*w) s := by
  refine ((((hy.fun_pow 2).const_mul (2/3)).const_sub (-1)).fun_add
    (hy.fun_pow 4)).congr_deriv ?_
  norm_num
  ring

theorem dd : HasDerivAt (fun t => d (y t)) ((4*y s^3 - 16/3*y s)*w) s := by
  refine ((((hy.fun_pow 2).const_mul (8/3)).const_sub (-1/3)).fun_add
    (hy.fun_pow 4)).congr_deriv ?_
  norm_num
  ring

include hq

theorem dr : HasDerivAt (fun t => r (q t) (y t)) (v + 8*y s*w) s := by
  refine (hq.fun_add ((hy.fun_pow 2).const_mul 4)).congr_deriv ?_
  norm_num
  ring

def tangentC (q y : ℝ) : ℝ := 8*y*(1-y^2) - 2*y*r q y - 2*y

theorem dc : HasDerivAt (fun t => c (q t) (y t))
    ((1-y s^2)*v + tangentC (q s) (y s)*w) s := by
  have a := (hy.fun_pow 2).const_sub (1:ℝ)
  refine ((a.fun_mul (dr hq hy)).fun_sub (hy.fun_pow 2)).congr_deriv ?_
  unfold tangentC
  norm_num
  ring

theorem dell : HasDerivAt (fun t => ell (q t) (y t))
    (normal (q s) (y s)*v + lateral (q s) (y s)*w) s := by
  have hr := dr hq hy
  have h₀ := ((hy.fun_pow 2).const_mul 4).fun_add ((hy.fun_pow 4).const_mul 2)
  have h₁ := h₀.fun_add ((db hy).fun_mul hr)
  have h₂ := h₁.fun_add (((dd hy).fun_mul (hr.fun_pow 2)).div_const 2)
  have h₃ := h₂.fun_sub ((hr.fun_pow 3).div_const 3)
  refine (h₃.fun_sub ((hr.fun_pow 4).div_const 4)).congr_deriv ?_
  unfold lateral normal
  norm_num
  ring

/-- Normal component of the Hessian action on the parabola. -/
def hn (u v w : ℝ) : ℝ := (4*u^3-4/3*u)*w + d u*(v+8*u*w)

/-- Tangential component of the Hessian action on the parabola. -/
def ht (u v w : ℝ) : ℝ :=
  (8+24*u^2+8*b u)*w + (4*u^3-4/3*u)*(v+8*u*w) + 8*u*hn u v w

theorem dNormal (h : r (q s) (y s) = 0) :
    HasDerivAt (fun t => normal (q t) (y t)) (hn (y s) v w) s := by
  have hr := dr hq hy
  have hg := (db hy).fun_add ((dd hy).fun_mul hr)
  refine ((hg.fun_sub (hr.fun_pow 2)).fun_sub (hr.fun_pow 3)).congr_deriv ?_
  unfold hn
  norm_num [h]

theorem dLateral (h : r (q s) (y s) = 0) :
    HasDerivAt (fun t => lateral (q t) (y t)) (ht (y s) v w) s := by
  have hr := dr hq hy
  have ha := ((hy.fun_pow 3).const_mul 4).fun_sub (hy.const_mul (4/3))
  have hb := ((hy.fun_pow 3).const_mul 4).fun_sub (hy.const_mul (16/3))
  have h₀ := (hy.const_mul 8).fun_add ((hy.fun_pow 3).const_mul 8)
  have h₁ := (h₀.fun_add (ha.fun_mul hr)).fun_add
      ((hb.fun_mul (hr.fun_pow 2)).div_const 2)
  refine (h₁.fun_add ((hy.const_mul 8).fun_mul (dNormal hq hy h))).congr_deriv ?_
  unfold ht normal
  norm_num [h]
  ring

theorem dTangentC (h : y s = 0) (h' : q s = 0) :
    HasDerivAt (fun t => tangentC (q t) (y t)) (6*w) s := by
  have ha := (hy.const_mul 8).fun_mul ((hy.fun_pow 2).const_sub 1)
  have hb := (hy.const_mul 2).fun_mul (dr hq hy)
  refine ((ha.fun_sub hb).fun_sub (hy.const_mul 2)).congr_deriv ?_
  norm_num [h,h',r]
  ring

end

end LagrangeNewtonExample
