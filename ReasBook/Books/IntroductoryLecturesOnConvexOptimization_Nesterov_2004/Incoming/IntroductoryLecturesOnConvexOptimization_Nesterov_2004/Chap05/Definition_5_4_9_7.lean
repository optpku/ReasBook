/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Calculus.Gradient.ProdSlice

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_9_7.lean
Definition 5.4.9.7 pairs the auxiliary derivatives of `f(y, t)`. The first component
`g₁(y, t)` is the gradient at `y` of the slice with `t` fixed. The second component
`g₂(y, t)` is the scalar derivative at `t` of the slice with `y` fixed.
The gradient uses a complete real inner product space, while the scalar derivative
is defined for arbitrary `E`. The textbook's Euclidean space is a special case. -/
#check (@_root_.ReasLib.prodSliceDerivatives :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E × ℝ → ℝ) → E → ℝ → E × ℝ)

#check (@_root_.auxiliaryGradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E × ℝ → ℝ) → E → ℝ → E)

#check (@_root_.auxiliaryTimeDerivative : ∀ {E : Type u}, (E × ℝ → ℝ) → E → ℝ → ℝ)

#check (@_root_.ReasLib.prodSliceDerivatives_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E × ℝ → ℝ) (y : E) (t : ℝ),
    ReasLib.prodSliceDerivatives f y t = (auxiliaryGradient f y t, auxiliaryTimeDerivative f y t))

#check (@_root_.ReasLib.prodSliceDerivatives_fst :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E × ℝ → ℝ) (y : E) (t : ℝ),
    (ReasLib.prodSliceDerivatives f y t).1 = auxiliaryGradient f y t)

#check (@_root_.ReasLib.prodSliceDerivatives_snd :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E × ℝ → ℝ) (y : E) (t : ℝ),
    (ReasLib.prodSliceDerivatives f y t).2 = auxiliaryTimeDerivative f y t)
