/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import ReasLib.Optimization.LineSearch.Wolfe.Nonexistence

-- The derivative of the affine profile `t ↦ -t` is constantly `-1`.
-- Declaration mapping: `deriv_neg_id_eq` → `deriv_neg''`.
#check (_root_.deriv_neg'' (𝕜 := ℝ) : ∀ x : ℝ, deriv (fun t : ℝ ↦ -t) x = -1)

-- Declaration mapping: `wolfe_curvature_implies_sigma_ge_one_for_neg_id` →
-- `LineSearch.Wolfe.one_le_sigma_of_neg_id_step` (private), and
-- `no_wolfe_step_for_neg_id` → `LineSearch.Wolfe.neg_id_no_step` (private).
-- Declaration mapping: `existsLineSearchProfileWithoutWolfeStep` →
-- `LineSearch.Wolfe.exists_profile_without_step`.
/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Exercise_2_7.lean
For admissible Wolfe–Powell parameters `0 < ρ < σ < 1`, there is a differentiable
real line-search profile `φ` for which no real steplength satisfies the weak
Wolfe–Powell rule with slope function `deriv φ`. -/
#check (_root_.LineSearch.Wolfe.exists_profile_without_step :
  ∀ (ρ σ : ℝ), WolfePowellParameters ρ σ →
    ∃ φ : ℝ → ℝ, Differentiable ℝ φ ∧
      ∀ α : ℝ, ¬ WolfePowellCondition φ (deriv φ) ρ σ α)
