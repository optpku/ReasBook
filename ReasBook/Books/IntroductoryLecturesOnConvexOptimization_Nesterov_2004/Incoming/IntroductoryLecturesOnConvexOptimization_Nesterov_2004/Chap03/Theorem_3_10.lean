/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

import ReasLib.Analysis.Convex.Composition

universe u

section

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]
variable {domψ : Set X} {I : Set ℝ} {ψ : X → ℝ} {φ : ℝ → ℝ}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_10.lean
Theorem 3.10. A convex inner function and an outer function that is convex on a containing set
and nondecreasing on the inner image give a convex composition. -/
#check (_root_.ConvexOn.comp_of_monotoneOn_image :
  ConvexOn ℝ I φ →
    ConvexOn ℝ domψ ψ →
    MonotoneOn φ (ψ '' domψ) →
    ψ '' domψ ⊆ I →
    ConvexOn ℝ domψ (φ ∘ ψ))

/- The real-module specialization of Mathlib's composition rule assumes outer convexity directly
on the inner image. Restricting outer convexity from a containing set to that image using
`ConvexOn.subset` requires the image itself to be convex. -/
#check (_root_.ConvexOn.comp :
  ConvexOn ℝ (ψ '' domψ) φ →
    ConvexOn ℝ domψ ψ →
    MonotoneOn φ (ψ '' domψ) →
    ConvexOn ℝ domψ (φ ∘ ψ))

end
