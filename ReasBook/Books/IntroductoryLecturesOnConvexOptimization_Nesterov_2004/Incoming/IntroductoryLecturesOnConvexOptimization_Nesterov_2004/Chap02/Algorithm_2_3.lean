/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Algorithm_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Lemma_2_16
import ReasLib.Optimization.Algorithms.AcceleratedGradient.FixedStep

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Algorithm_2_3.lean
The type-I optimal method is given on ℝⁿ in the text. This formalization uses a real Hilbert
space and recursively updates the iterate, estimating-sequence center, and curvature. The
coefficient comes from the positive root of the quadratic in step (a), and the interpolation
point from the weighted formula in step (b). The exact gradient step in step (c) supplies
the descent estimate used in the general optimal-method scheme.
-/
#check (@_root_.ReasLib.Optimization.FixedStepAcceleratedGradient.trajectory :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → ℝ → ℝ → E → ℝ → ℕ → E × E × ℝ)

#check (@_root_.ReasLib.Optimization.FixedStepAcceleratedGradient.toRecurrence :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ),
    0 < L → 0 ≤ mu → mu < L → 0 < gamma0 → OptimalMethodRecurrence f L mu x0 gamma0)

#check (@_root_.constantStepSchemeIToGeneralOptimalMethodScheme :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) (hL : 0 < L),
    0 ≤ mu → mu < L → 0 < gamma0 →
    Differentiable ℝ f → LipschitzWith ⟨L, le_of_lt hL⟩ (∇ f) →
    GeneralOptimalMethodScheme f L mu x0 gamma0)
