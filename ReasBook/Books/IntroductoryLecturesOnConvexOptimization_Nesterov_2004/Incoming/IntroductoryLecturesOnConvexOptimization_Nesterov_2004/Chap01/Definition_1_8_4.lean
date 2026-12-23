/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_8_3
import ReasLib.Analysis.Calculus.Gradient.Taylor

variable {n : ℕ} (A : {M : Matrix (Fin n) (Fin n) ℝ // M.PosDef})

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_8_4.lean
On the weighted space induced by the positive definite matrix `A`, Definition 1.8.4
asks whether the remainder after subtracting `f x + ⟪g, h⟫_[A] + (1/2) ⟪H h, h⟫_[A]`
from `f (x + h)` is little-o of `‖h‖[A]²` as `h` tends to zero.

The expansion determines the gradient witness `g` and is invariant under replacing
`H` by its weighted adjoint average. Restriction to a line in direction `d` gives
linear coefficient `⟪g, d⟫_[A]` and quadratic coefficient `⟪H d, d⟫_[A] / 2`.
A genuine continuous gradient on a positive-radius ball about `x`, with value `g`
and Fréchet derivative `H` at `x`, suffices for the expansion. The expansion
alone need not give a derivative of the total gradient.
-/
#check (_root_.HasSecondOrderExpansionAt (E := Matrix.PosDef.WeightedSpace A) :
  (Matrix.PosDef.WeightedSpace A → ℝ) → Matrix.PosDef.WeightedSpace A →
    (Matrix.PosDef.WeightedSpace A →L[ℝ] Matrix.PosDef.WeightedSpace A) →
    Matrix.PosDef.WeightedSpace A → Prop)
