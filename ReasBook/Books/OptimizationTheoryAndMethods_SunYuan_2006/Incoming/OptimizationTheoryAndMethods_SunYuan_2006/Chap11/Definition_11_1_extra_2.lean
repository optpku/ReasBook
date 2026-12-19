/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_2
import ReasLib.Optimization.LineSearch.FeasibleStep

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Definition_11_1_extra_2.lean
The coefficient `c1` lies in `(0, 1)`, and `d` satisfies the feasible-descent conditions
(11.1.1)–(11.1.2) at `xk`. The positive trial `α` is feasible and satisfies the Chapter 2
Armijo test with gradient witness `gradient f xk`. The trial at `2 * α` fails the combined
feasibility and sufficient-decrease test.

The feasible descent condition combines `IsFeasibleDirectionAt` and `IsDescentDirectionAt`
in `LineSearch.IsFeasibleGradientDescent`. The trial test combines feasibility with
`armijoBacktrackingAccepts`.
-/
#check (_root_.IsFeasiblePointArmijoStep :
  (f : E → ℝ) → (X : Set E) → (xk d : E) → (c1 α : ℝ) → Prop)

#check (_root_.feasiblePointArmijoAccepts :
  (f : E → ℝ) → (X : Set E) → (c1 : ℝ) → (xk d : E) → (α : ℝ) → Prop)

#check (_root_.feasiblePointArmijoAccepts_iff :
  ∀ (f : E → ℝ) (X : Set E) (c1 : ℝ) (xk d : E) (α : ℝ),
    feasiblePointArmijoAccepts f X c1 xk d α ↔
      xk + α • d ∈ X ∧ armijoBacktrackingAccepts f c1 xk (gradient f xk) d α)

#check (_root_.feasiblePointArmijoAccepts_iff_step_mem_and_armijo :
  ∀ (f : E → ℝ) (X : Set E) (c1 : ℝ) (xk d : E) (α : ℝ),
    feasiblePointArmijoAccepts f X c1 xk d α ↔
      xk + α • d ∈ X ∧ f (xk + α • d) ≤ f xk + c1 * α * inner ℝ d (gradient f xk))

#check (_root_.IsFeasiblePointArmijoStep.subsingleton :
  ∀ (f : E → ℝ) (X : Set E) (xk d : E) (c1 α : ℝ),
    Subsingleton (IsFeasiblePointArmijoStep f X xk d c1 α))

#check (_root_.IsFeasiblePointArmijoStep.step_mem :
  ∀ {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ},
    IsFeasiblePointArmijoStep f X xk d c1 α → xk + α • d ∈ X)

#check (_root_.IsFeasiblePointArmijoStep.armijo :
  ∀ {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ},
    IsFeasiblePointArmijoStep f X xk d c1 α →
      f (xk + α • d) ≤ f xk + c1 * α * inner ℝ d (gradient f xk))

#check (_root_.IsFeasiblePointArmijoStep.double_lt_of_mem :
  ∀ {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ},
    IsFeasiblePointArmijoStep f X xk d c1 α →
      xk + (2 * α) • d ∈ X →
        f (xk + (2 * α) • d) > f xk + c1 * (2 * α) * inner ℝ d (gradient f xk))

#check (_root_.isFeasiblePointArmijoStep_iff :
  ∀ {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ},
    IsFeasiblePointArmijoStep f X xk d c1 α ↔
      c1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        LineSearch.IsFeasibleGradientDescent f xk X d ∧
          0 < α ∧
            feasiblePointArmijoAccepts f X c1 xk d α ∧
              ¬ feasiblePointArmijoAccepts f X c1 xk d (2 * α))

end
