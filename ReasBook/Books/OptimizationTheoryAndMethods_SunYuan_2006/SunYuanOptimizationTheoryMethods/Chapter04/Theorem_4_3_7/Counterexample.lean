/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.Run
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.Distance

/-!
# Sun–Yuan (4.3.43) fails even with restart period equal to the dimension

The gradient steps have even indices, the conjugate steps odd indices. The
two-step superquadratic estimate holds along the former and fails along
the latter. All iterates are nonstationary and the exact steps are unique.
-/

noncomputable section

namespace TwoStepRestart

open Filter Topology

theorem bounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f run.x0) := by
  have hf : ContDiff ℝ 2 f := smooth.of_le (by norm_num)
  exact lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn (by simp)
    isOpen_univ (by simpa using (convex_univ : Convex ℝ (Set.univ : Set V)))
    (by simpa using hf.contDiffOn) (core run.x0 X).exists_lower_hessianOn_univ

theorem geometric (j : ℕ) : (seq j).t ≤ (2/3:ℝ)^j*initial.t := by
  induction j with
  | zero => simp [seq]
  | succ j ih =>
    rw [seq_succ, (block (seq j)).rat, pow_succ', mul_assoc]
    exact (block (seq j)).mid.info.vhi.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem even_rate :
    Asymptotics.IsLittleO atTop (fun j : ℕ => X (2*j+2)) (fun j => ‖X (2*j)‖^2) := by
  have ht : Tendsto (fun j : ℕ => 27*((2/3:ℝ)^j*initial.t)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2/3:ℝ)) (by norm_num)
      (by norm_num)).mul_const initial.t).const_mul 27
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with j hj
  change 27*((2/3:ℝ)^j*initial.t) < c at hj
  simp only [Real.norm_eq_abs, abs_pow, abs_norm, show 2*j+2 = 2*(j+1) by omega,
    X_even, seq_succ]
  exact (even_estimate (seq j)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hj, geometric j]) (sq_nonneg _))

theorem odd_bound (j : ℕ) :
    1/100000000 * ‖X (2*j+1)‖^2 < ‖X (2*j+1+2)‖ := by
  rw [show 2*j+1+2 = 2*(j+1)+1 by omega, X_odd, X_odd, seq_succ]
  exact odd_estimate (seq j)

theorem failure : ¬RestartNStepSuperquadraticRate X 2 0 := by
  intro h
  obtain ⟨j, hj⟩ := eventually_atTop.1 (h.bound (by norm_num : (0:ℝ) < 1/100000000))
  have hu := hj (2*j+1) (by omega)
  simp only [sub_zero, dist_zero_right, Real.norm_eq_abs, abs_pow, abs_norm] at hu
  exact (odd_bound j).not_ge hu

/-- The same exact-search run works for both weights 0 (FR) and 1 (PRP).
Even the stronger restart-index conclusion does not extend to all indices. -/
theorem counterexample (w : ℝ) :
    ∃ (p : ConjugateGradientRun V f) (h : p.HasRestartRateAssumptions 2 w),
      let z := p.restartRatePoint 2 h.toHasSourceRestartRateAssumptions
      Bornology.IsBounded (lowerLevelSetOn Set.univ f p.x0) ∧
      (∀ k, p.g k ≠ 0 ∧ 0 < p.α k ∧ ∀ b,
        IsExactLineSearchStepOnNonnegativeRay f (p.x k) (p.d k) b → b = p.α k) ∧
      Asymptotics.IsLittleO atTop (fun j : ℕ => p.x (j*2+2)-z)
        (fun j => dist (p.x (j*2)) z ^ 2) ∧
      ¬RestartNStepSuperquadraticRate p.x 2 z := by
  refine ⟨run, assumptions w, ?_⟩
  dsimp only
  rw [point]
  refine ⟨bounded, fun k => ⟨nz k,unique k⟩, ?_, failure⟩
  simp only [sub_zero, dist_zero_right, Nat.mul_comm _ 2]
  exact even_rate

end TwoStepRestart
