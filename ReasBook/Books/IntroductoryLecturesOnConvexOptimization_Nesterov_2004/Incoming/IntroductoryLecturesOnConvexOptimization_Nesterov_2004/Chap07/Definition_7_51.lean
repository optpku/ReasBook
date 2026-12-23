/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_44
import ReasLib.Analysis.Convex.Subdifferential.WithTop

noncomputable section

open scoped WithTopConvexAnalysis

universe u v

variable {U : Type u} {X : Type v} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable (Ψ : U → X → ℝ) (u : U) (x : X)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_51.lean
Definition 7.51. The subgradients of `Ψ` with respect to the second argument at `(u, x)` are
the elements of the whole-space subdifferential `∂[Set.univ] (Ψ u)(x)` of the partial map
`x' ↦ Ψ u x'` at `x`. -/
#check (_root_.subdifferentialWithin (Set.univ : Set X) (Ψ u) x : Set X)

variable (g : X)

/- Membership is exactly the global affine lower-support inequality for the partial map.
The relative criterion specializes to this bound because both `x` and every comparison
point `y` belong to `Set.univ`. -/
#check (_root_.mem_subdifferentialWithin_univ_iff (f := Ψ u) (x := x) (g := g) :
  g ∈ _root_.subdifferentialWithin (Set.univ : Set X) (Ψ u) x ↔
    ∀ y : X, Ψ u y ≥ Ψ u x + inner ℝ g (y - x))

end
