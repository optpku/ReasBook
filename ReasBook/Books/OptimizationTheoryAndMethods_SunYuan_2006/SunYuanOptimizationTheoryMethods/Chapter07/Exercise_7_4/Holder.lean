/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convergence.QOrder
import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.Step

/-! # A nonterminating Levenberg–Marquardt sequence of exact Q-order 3/2 -/

open Filter Matrix
open scoped LeastSquares Topology RealInnerProductSpace

noncomputable section

namespace HolderLM

def X (k : ℕ) := lift (iter k)

def run := InexactLM.make r X (fun k => step (iter k)) 1 ⟨zero_lt_one, le_rfl⟩
  (fun k => (iter_small k).approx) (fun k => (iter_small k).ratio)
  (fun k => (iter_small k).interior) (fun k => (update (iter k)).symm)

theorem active (k : ℕ) : run.activeAt k := norm_pos_iff.mpr (iter_small k).grad_ne

theorem stopping : run.IsExactStoppingRun :=
  ⟨rfl, fun k h => (not_lt_of_ge h (active k)).elim⟩

theorem exact_step (k : ℕ) (hk : run.activeAt k) :
    (run.subproblem k (run.acceptIndex k) hk le_rfl).IsSolution
      (run.step k (run.acceptIndex k)) :=
  (iter_small k).exact_step

theorem size (k : ℕ) : ‖X k‖ = iter k := by
  rw [X, lift_norm, abs_of_pos (iter_small k).pos]

theorem upper (k : ℕ) : iter k ≤ (1/4:ℝ)^k * (1/64) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter_succ, pow_succ]
    linarith only [ih, (iter_small k).shrink]

theorem tends : Tendsto iter atTop (𝓝 0) := by
  refine squeeze_zero (fun k => (iter_small k).pos.le) upper ?_
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (1/4:ℝ)) (by norm_num) (by norm_num)).mul_const (1/64)

theorem converges : Tendsto X atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (by simp_rw [size]; exact tends)

theorem order : HasQOrderConvergenceTo X 0 (3/2) 1 := by
  refine ⟨by norm_num, zero_lt_one, converges, ?_⟩
  have hu : Tendsto (fun k => u (iter k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using! deriv_u_zero.continuousAt.tendsto.comp tends
  have hh : Tendsto (fun k => h (iter k)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using! (deriv_h 0).continuousAt.tendsto.comp tends
  have ht : Tendsto (fun k => (h (iter k) + iter k*u (iter k))/(1+u (iter k)^2))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using! (hh.add (tends.mul hu)).div ((hu.pow 2).const_add 1) (by norm_num)
  apply ht.congr'
  filter_upwards with k
  simp only [qErrorRatio, sub_zero, size, iter_succ, nextX]
  have hn := (iter_small k).upos
  change _ = _ / u (iter k)
  field_simp

theorem failure : ¬HasQuadraticConvergenceTo X 0 := by
  intro hq
  obtain ⟨C, _, hC⟩ := hq.isBigO.exists_pos
  have ht : Tendsto (fun k => C*√(iter k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using! tends.sqrt.const_mul C
  obtain ⟨k,hk,hl⟩ := (hC.bound.and (ht.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  simp only [sub_zero, Real.norm_eq_abs, abs_pow, size, iter_succ] at hk
  have a := iter_small k
  have he : C * iter k^2 = C*√(iter k) * u (iter k) := by
    rw [a.root]
    linear_combination -C * iter k * Real.sq_sqrt a.pos.le
  rw [abs_of_pos a.pos, abs_of_pos a.next.pos, he] at hk
  linarith only [hk, a.next_bounds.1, mul_lt_mul_of_pos_right hl a.upos]

end HolderLM
