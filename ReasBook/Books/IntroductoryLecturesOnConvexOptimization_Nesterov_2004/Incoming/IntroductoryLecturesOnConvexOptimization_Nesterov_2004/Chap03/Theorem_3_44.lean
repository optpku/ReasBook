/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.StrongConvex.Subdifferential

open scoped WithTopConvexAnalysis

universe u

/- For real-valued objectives the relative subdifferential uses the same textbook spelling
`∂[Q] f(x)` as for extended-real objectives. It is the constrained subdifferential after
pointwise coercion to `WithTop ℝ`. This view and its affine lower-support characterization
apply on seminormed real inner-product spaces. -/
scoped[WithTopConvexAnalysis] notation:max "∂[" Q "] " f:arg "(" x:arg ")" =>
  subdifferentialWithin Q f x

#check (@_root_.subdifferentialWithin :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E],
    Set E → (E → ℝ) → E → Set E)

#check (@_root_.mem_subdifferentialWithin_iff :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {x g : E},
    g ∈ ∂[Q] f(x) ↔
      x ∈ Q ∧ ∀ ⦃y : E⦄, y ∈ Q → f y ≥ f x + inner ℝ g (y - x))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_44.lean
Theorem 3.44 gives a quadratic affine lower bound at a feasible subgradient of a strongly
convex real-valued objective on a constraint set in a normed real inner-product space. -/
#check (@_root_.StrongConvexOn.lower_bound_of_mem_subdifferentialWithin :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {μ : ℝ} {f : E → ℝ} {x y g : E},
    StrongConvexOn Q μ f → g ∈ ∂[Q] f(x) → y ∈ Q →
      f y ≥ f x + inner ℝ g (y - x) + (μ / 2) * ‖y - x‖ ^ (2 : ℕ))
