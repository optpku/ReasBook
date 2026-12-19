/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_2
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_1_extra_1
import ReasLib.Optimization.LineSearch.FeasibleStep
import Mathlib.Tactic.Recall

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Layer triage:
-- * source-facing: `IsFeasiblePointArmijoStep`
-- * core/canonical reused from earlier project owners:
--   `IsFeasibleDescentDirection`, `armijoBacktrackingAccepts`
-- * bridge/view: `feasiblePointArmijoAccepts`, `isFeasiblePointArmijoStep_iff`

-- Domain sampling:
-- * primitive feasible-direction owner: `IsFeasibleDirectionAt`
-- * primitive descent-direction owner: `IsDescentDirectionAt`
-- * combined Chapter 11 owner: `IsFeasibleDescentDirection`
-- * canonical Chapter 2 Armijo owner: `armijoBacktrackingAccepts`

-- Semantic recall: Chapter 11 already owns the feasible-descent notion in
-- `Definition_11_1_extra_1`, while Chapter 2 already owns the Armijo sufficient-decrease
-- predicate `armijoBacktrackingAccepts`. This file keeps the Chapter 11 feasible-step predicate
-- only as the constrained bridge: feasibility of the trial point plus the canonical Chapter 2
-- Armijo test with gradient witness `gradient f xk`.

#check @_root_.feasiblePointArmijoAccepts

#check @_root_.feasiblePointArmijoAccepts_iff

#check @_root_.feasiblePointArmijoAccepts_iff_step_mem_and_armijo

#check @_root_.IsFeasiblePointArmijoStep

/-- `IsFeasiblePointArmijoStep f X xk d c1 α` is proposition-valued. -/
instance isFeasiblePointArmijoStepSubsingleton
    (f : E → ℝ) (X : Set E) (xk d : E) (c1 α : ℝ) :
    Subsingleton (IsFeasiblePointArmijoStep f X xk d c1 α) := inferInstance

#check @_root_.IsFeasiblePointArmijoStep.step_mem

#check @_root_.IsFeasiblePointArmijoStep.armijo

/-- If the doubled step is feasible, then its Armijo inequality fails strictly. -/
theorem IsFeasiblePointArmijoStep.maximal
    {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ}
    (h : IsFeasiblePointArmijoStep f X xk d c1 α) :
    xk + (2 * α) • d ∈ X →
      f (xk + (2 * α) • d) > f xk + c1 * (2 * α) * inner ℝ d (gradient f xk) := by
  intro hdouble
  have hnot :
      ¬ f (xk + (2 * α) • d) ≤ f xk + c1 * (2 * α) * inner ℝ d (gradient f xk) := by
    intro harmijo
    have haccept :
        feasiblePointArmijoAccepts f X c1 xk d (2 * α) :=
      (feasiblePointArmijoAccepts_iff_step_mem_and_armijo f X c1 xk d (2 * α)).2
        ⟨hdouble, harmijo⟩
    exact h.double_not_accepted haccept
  exact lt_of_not_ge hnot

#check @_root_.isFeasiblePointArmijoStep_iff
example {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ} :
    IsFeasiblePointArmijoStep f X xk d c1 α ↔
      c1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        IsFeasibleDescentDirection f xk X d ∧
          0 < α ∧
            feasiblePointArmijoAccepts f X c1 xk d α ∧
              ¬ feasiblePointArmijoAccepts f X c1 xk d (2 * α) := by
  apply _root_.isFeasiblePointArmijoStep_iff

end
