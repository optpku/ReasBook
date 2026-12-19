/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_5_2
import ReasLib.Analysis.Convex.Conjugate.WithTopSubdifferential

open scoped ConvexAnalysis WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_2.lean
Proposition 6.2 gives the Fenchel–Young equality at a subgradient of an extended-valued
function on a real inner-product space. The membership `g ∈ ∂ f(x)` supplies the finite
primal value and affine lower support at `x`. -/
#check (@_root_.add_fenchelDual_eq_inner_of_mem_subdifferential :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {x g : E}, g ∈ ∂ f(x) →
      withTopToEReal (f x) + (f⋆) g = (inner ℝ g x : EReal))

/- The corresponding dual affine lower support expresses `x ∈ ∂ f*(g)` on the
`EReal`-valued Fenchel dual. By `mem_finite_domain_iff`, both occurrences of
`finite_domain` express the chapter's `dom` on `EReal`-valued functions: membership
requires that the value differ from both `⊤` and `⊥`. -/
#check (@_root_.fenchelDual_lower_support_of_mem_subdifferential :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {x g : E}, g ∈ ∂ f(x) →
      g ∈ finite_domain (f⋆) ∧
        ∀ ⦃h : E⦄, h ∈ finite_domain (f⋆) →
          (f⋆) h ≥ (f⋆) g + (inner ℝ x (h - g) : EReal))
