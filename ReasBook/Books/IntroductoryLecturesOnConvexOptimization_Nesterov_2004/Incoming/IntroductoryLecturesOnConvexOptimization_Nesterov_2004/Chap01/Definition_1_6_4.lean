/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_6_1
import ReasLib.Optimization.Algorithms.GradientDescent.Armijo

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_6_4.lean
Definition 1.6.4 gives the two-sided Armijo rule for a step-size schedule on the recursive
gradient-method trajectory. Each scheduled step produces the next iterate. The objective
is differentiable at every iterate, so the displayed gradient is genuine. The rule requires
`0 < α < β < 1` and positive step sizes. At each iterate it bounds the objective decrease
below and above by `α` and `β` times the inner product of the gradient with the current
iterate minus the next. The defining conditions apply to real Hilbert spaces, including the
source setting `ℝⁿ`. -/
#check (_root_.SatisfiesArmijoRule :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → (ℕ → ℝ) → E → ℝ → ℝ → Prop)

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The constant zero objective with initial point `0` and unit step sizes satisfies the Armijo
rule for the canonical parameters `α = 1 / 4` and `β = 1 / 2`. -/
theorem zero_zero_constOne_satisfiesArmijoRule :
    SatisfiesArmijoRule (fun _ : E ↦ 0) (fun _ : ℕ ↦ 1) (0 : E)
      (1 / 4 : ℝ) (1 / 2 : ℝ) := by
  dsimp [SatisfiesArmijoRule]
  refine ⟨?_, by positivity, by norm_num, by norm_num, ?_, ?_⟩
  · intro k
    exact
      (show DifferentiableAt ℝ (fun _ : E ↦ (0 : ℝ))
          ((gradientMethod (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : E ↦ 0) (0 : E)) k) from
        differentiableAt_const (0 : ℝ))
  · intro k
    norm_num
  · intro k
    constructor <;> simp

end
