/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_6
import ReasLib.Analysis.Convergence.ObjectiveGap

section

universe u

variable {α : Type u}

/-
Primary domain: scalar convergence rates for fixed-parameter internal suboptimality gaps.

Owner declarations sampled before refining:
* `HasGeometricRateOfConvergence`
* `of_step_bound`
* `exp_bound` in `Chap01/Definition_1_2_6.lean`
* `IsGLB (Set.range (f tk)) optimalValue`, the canonical infimum-value owner interface used
  across the project for exact optimal values

Best owner abstractions:
* `HasGeometricRateOfConvergence` on the scalar gap sequence
  `j ↦ f tk (x j) - optimalValue`
* `IsGLB (Set.range (f tk)) optimalValue` for the fixed-`t_k` optimal value

Source/core/bridge triage:
* source-facing: Proposition 2.30 and its nonnegative-optimal-value corollary
* core/canonical: the exact optimal-value hypothesis above together with
  `HasGeometricRateOfConvergence Δ (√q_f) (2 * Δ 0)`
* bridge/view: the exponential estimate from `exp_bound`

Primitive data:
* the fixed-parameter objective `f tk`
* the exact optimal value `optimalValue`
* the internal trajectory `x`
* the one-step contraction hypothesis
* the exact optimal-value hypothesis

Derived API:
* the scalar gap sequence `Δ`
* the owner geometric-rate statement
* the owner exponential consequence via `exp_bound`
* the specialization using `0 ≤ optimalValue`

No public lower-bound-only surrogate for `optimalValue` is kept: the source-facing gap
`f(t_k; x_j) - f^*(t_k)` is recorded against the actual infimum value.
-/

/-- Helper for Proposition 2.30: exact optimality of `optimalValue` makes every internal gap
`f tk (x j) - optimalValue` nonnegative. -/
lemma sub_nonneg_of_isGLB_range
    {f : ℝ → α → ℝ} {tk optimalValue : ℝ} {x : ℕ → α}
    (hoptimal : IsGLB (Set.range (f tk)) optimalValue) (j : ℕ) :
    0 ≤ f tk (x j) - optimalValue := by
  -- The infimum property gives `optimalValue ≤ f tk (x j)`, which is exactly the desired gap
  -- nonnegativity after rearranging.
  exact sub_nonneg.mpr <| hoptimal.1 ⟨x j, rfl⟩

/-- Helper for Proposition 2.30: when the exact optimal value is nonnegative, the initial
suboptimality gap is bounded by the initial objective value. -/
lemma initial_gap_le_initial_objective
    {f : ℝ → α → ℝ} {tk optimalValue : ℝ} {x : ℕ → α}
    (hoptimal_nonneg : 0 ≤ optimalValue) :
    f tk (x 0) - optimalValue ≤ f tk (x 0) := by
  -- Subtracting a nonnegative number can only decrease the initial objective value.
  nlinarith

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_30.lean
Proposition 2.30. The internal suboptimality gaps at the fixed parameter have geometric
rate with contraction factor `1 - √q_f` and coefficient twice the initial gap.
-/
#check (_root_.HasGeometricRateOfConvergence.of_objective_gap_step :
  ∀ {α : Type u} (f : ℝ → α → ℝ) (tk optimalValue : ℝ) (x : ℕ → α) {qf : ℝ},
    qf ∈ Set.Ioc (0 : ℝ) 1 →
    IsGLB (Set.range (f tk)) optimalValue →
    (∀ j : ℕ, f tk (x (j + 1)) - optimalValue ≤
      (1 - Real.sqrt qf) * (f tk (x j) - optimalValue)) →
    HasGeometricRateOfConvergence (fun j : ℕ ↦ f tk (x j) - optimalValue)
      (Real.sqrt qf) (2 * (f tk (x 0) - optimalValue)))

/- The additional hypothesis `0 ≤ optimalValue` bounds the initial suboptimality gap
by the initial objective value, which can then be used in the exponential estimate. -/
#check (_root_.HasGeometricRateOfConvergence.objective_gap_le_exp_of_infimum_nonneg :
  ∀ {α : Type u} (f : ℝ → α → ℝ) (tk optimalValue : ℝ) (x : ℕ → α) {qf : ℝ},
    qf ∈ Set.Ioc (0 : ℝ) 1 →
    IsGLB (Set.range (f tk)) optimalValue →
    (∀ j : ℕ, f tk (x (j + 1)) - optimalValue ≤
      (1 - Real.sqrt qf) * (f tk (x j) - optimalValue)) →
    0 ≤ optimalValue →
    ∀ j : ℕ,
      f tk (x j) - optimalValue ≤ (2 * f tk (x 0)) * Real.exp (-(Real.sqrt qf * (j : ℝ))))

end
