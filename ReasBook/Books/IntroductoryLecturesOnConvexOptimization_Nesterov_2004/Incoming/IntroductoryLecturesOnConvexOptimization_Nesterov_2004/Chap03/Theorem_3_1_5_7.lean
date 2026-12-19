/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_19

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_5_7.lean
Theorem 3.1.5.7: every common regular subgradient `g ∈ ∂̂ f(X)` gives the affine increment formula
`f x₁ = f x₀ + ⟪g, x₁ - x₀⟫` on `X`. -/
#check (@_root_.eq_add_inner_of_mem_commonRegularSubdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Set V} {f : V → ℝ} {g x0 x1 : V},
    g ∈ ∂̂ f(X) → x0 ∈ X → x1 ∈ X → f x1 = f x0 + inner ℝ g (x1 - x0))

/- If the common regular subdifferential of `f` on a convex set `X` is nonempty, then
`f` is affine on every segment with endpoints in `X`. -/
#check (@_root_.map_segment_eq_of_commonRegularSubdifferential_nonempty :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Set V} {f : V → ℝ} (hX_convex : Convex ℝ X)
    (hfacet_nonempty : (∂̂ f(X)).Nonempty)
    {x0 x1 : V} (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1),
    f ((1 - α) • x0 + α • x1) = (1 - α) * f x0 + α * f x1)
