/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_39
import ReasLib.Analysis.Convex.MaxAffineModel

open scoped Gradient
open InnerProductSpace

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_40.lean
Definition 2.40 quadratically regularizes the max-type affine approximation of a nonempty
finite component family `fi` on a real Hilbert space. The same point `xBar` serves as the
base point of each component affine model and the center of the penalty. Evaluating the
composed objective at `x` adds `(γ / 2) * ‖x - xBar‖ ^ 2` to the finite maximum of the
component affine values, for any real regularization parameter `γ`.
-/
#check (_root_.ReasLib.Analysis.Convex.maxTypeAffineApproximation_regularized_apply :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (fi : ι → E → ℝ) (γ : ℝ) (xBar x : E),
    quadraticallyRegularizedObjective (maxTypeAffineApproximation fi xBar) γ xBar x =
      Finset.univ.sup' Finset.univ_nonempty
          (fun i : ι ↦ fi i xBar + inner ℝ (∇ (fi i) xBar) (x - xBar)) +
        (γ / 2) * ‖x - xBar‖ ^ (2 : ℕ))

#check (_root_.maxTypeAffineApproximation :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (ι → E → ℝ) → E → E → ℝ)

#check (_root_.maxTypeAffineApproximation_apply :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (fi : ι → E → ℝ) (xBar x : E),
    maxTypeAffineApproximation fi xBar x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ fi i xBar + inner ℝ (∇ (fi i) xBar) (x - xBar)))

#check (_root_.quadraticallyRegularizedObjective :
  ∀ {E : Type u} [NormedAddCommGroup E], (E → ℝ) → ℝ → E → E → ℝ)

#check (_root_.quadraticallyRegularizedObjective_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] (f : E → ℝ) (γ : ℝ) (xBar x : E),
    quadraticallyRegularizedObjective f γ xBar x =
      f x + (γ / 2) * ‖x - xBar‖ ^ (2 : ℕ))

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type v} [Fintype ι] [Nonempty ι]
variable (fi : ι → E → ℝ) (γ : ℝ) (xBar : E)

#check (_root_.quadraticallyRegularizedObjective (maxTypeAffineApproximation fi xBar) γ xBar :
  E → ℝ)

end
