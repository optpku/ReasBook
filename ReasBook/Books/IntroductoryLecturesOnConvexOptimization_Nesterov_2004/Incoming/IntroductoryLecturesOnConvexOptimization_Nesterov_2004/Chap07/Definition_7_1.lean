/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Optimality.RelativeAccuracy

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_1.lean
Definition 7.1 compares an attained value with a positive optimal value using two-sided relative
bounds. For a real-valued objective `f`, the attained value is `f xBar`.
-/
#check (_root_.IsRelativeAccuracy :
  ∀ {α : Type u} [Semiring α] [Preorder α], (fStar delta fBar : α) → Prop)

#check (_root_.isRelativeAccuracy_iff :
  ∀ {α : Type u} [Semiring α] [Preorder α] (fStar delta fBar : α),
    IsRelativeAccuracy fStar delta fBar ↔
      0 < fStar ∧ fStar ≤ fBar ∧ fBar ≤ (1 + delta) * fStar)

#check (_root_.isRelativeAccuracy_delta_nonneg :
  ∀ {α : Type u} [Semiring α] [LinearOrder α] [IsOrderedCancelAddMonoid α] [MulPosStrictMono α]
    {fStar delta fBar : α}, IsRelativeAccuracy fStar delta fBar → 0 ≤ delta)

/-- Source-facing form of Definition 7.1: the objective value at `xBar` has relative accuracy
`delta` with respect to `fStar` exactly when it satisfies the displayed positivity and two-sided
relative-error bounds. The condition `0 ≤ delta` is a derived consequence, not primitive data. -/
theorem isRelativeAccuracy_objectiveValue_iff
    {X : Type u} (f : X → ℝ) (fStar delta : ℝ) (xBar : X) :
    IsRelativeAccuracy fStar delta (f xBar) ↔
      0 < fStar ∧
        fStar ≤ f xBar ∧
          f xBar ≤ (1 + delta) * fStar :=
  isRelativeAccuracy_iff fStar delta (f xBar)
