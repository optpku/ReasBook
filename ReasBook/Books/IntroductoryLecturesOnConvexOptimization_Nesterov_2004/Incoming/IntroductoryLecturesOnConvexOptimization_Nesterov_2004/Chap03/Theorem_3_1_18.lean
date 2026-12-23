/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTop

section

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_18.lean
Theorem 3.1.18: every subgradient `g ∈ ∂f(x₀)` supports the lower level set
`𝓛_f(f(x₀)) = {x ∈ dom f | f x ≤ f x₀}` in the sense that
`⟪g, x₀ - x⟫ ≥ 0` for every point of that set.

Proof sketch: `mem_subdifferential_iff` gives `IsSubgradientAt f x₀ g`, so
`x₀ ∈ dom f` by `IsSubgradientAt.mem_dom`. If `f x ≤ f x₀`, then `x ∈ dom f`
as well. The affine lower-support inequality gives
`f x₀ + ⟪g, x - x₀⟫ ≤ f x ≤ f x₀`, which yields `⟪g, x₀ - x⟫ ≥ 0`. -/
#check (@_root_.subgradient_nonneg_on_sublevelSet_of_mem_subdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {x0 g : V},
    g ∈ ∂ f(x0) → ∀ {x : V}, f x ≤ f x0 → 0 ≤ inner ℝ g (x0 - x))

#check (@_root_.IsSubgradientAt.nonneg_inner_sub_of_le :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {x0 g : V},
    IsSubgradientAt f x0 g → ∀ {x : V}, f x ≤ f x0 → 0 ≤ inner ℝ g (x0 - x))

end
