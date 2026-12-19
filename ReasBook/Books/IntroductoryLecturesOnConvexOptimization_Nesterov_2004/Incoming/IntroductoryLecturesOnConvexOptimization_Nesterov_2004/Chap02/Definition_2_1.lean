/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

section

universe u v

set_option linter.hashCommand false

#check (_root_.IsMinOn.{u, v} :
  ∀ {α : Type u} {β : Type v} [Preorder β], (α → β) → Set α → α → Prop)

#check (_root_.isMinOn_univ_iff.{u, v} :
  ∀ {α : Type u} {β : Type v} [Preorder β] {f : α → β} {a : α},
    IsMinOn f Set.univ a ↔ ∀ x : α, f a ≤ f x)

variable {α : Type u}
variable (f : α → ℝ) (xStar : α)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_1.lean
Definition 2.1: for an objective `f : ℝⁿ → ℝ`, the unconstrained minimization problem
`min_{x ∈ ℝⁿ} f(x)` is the whole-space minimization problem, and a global minimizer is
canonically expressed by `IsMinOn f Set.univ xStar`. The generic checks cover arbitrary domains
and preordered codomains. The real-valued check below gives the `Set.univ` characterization on
any domain, including the textbook domain `ℝⁿ`. -/
#check (_root_.isMinOn_univ_iff : IsMinOn f Set.univ xStar ↔ ∀ x : α, f xStar ≤ f x)

end
