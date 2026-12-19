/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_5

noncomputable section

universe u v w

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

section

variable (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal)
  (x : E₁) (z : E₃) (h : E₁) (v : E₃)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_6_9.lean
Definition 5.4.6.9 identifies `D₁`, `D₂`, and `D₃` as the first three directional
derivatives of the composed barrier `Ψ(x, z) = Φ (ξ x, z) + β^3 F x` at `(x, z)`
along `(h, v)`. They are the derivatives of the corresponding line restriction at zero.
The checks apply Mathlib's `lineDeriv` and the second- and third-order operators from
`ReasLib.Analysis.Calculus.LineDeriv.Iterated` to the barrier built from `F`, `Φ`, `ξ`,
and `β` by `coneCompositionBarrier` in `ReasLib.Analysis.Convex.ConeCompositionBarrier`. -/
#check (_root_.lineDeriv ℝ (_root_.coneCompositionBarrier F Φ ξ β) (x, z) (h, v) : ℝ)
#check (_root_.secondDirectionalDerivative (_root_.coneCompositionBarrier F Φ ξ β) (x, z) (h, v) : ℝ)
#check (_root_.thirdDirectionalDerivative (_root_.coneCompositionBarrier F Φ ξ β) (x, z) (h, v) : ℝ)

end

end
