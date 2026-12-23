/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.RestartingGradient

open scoped Gradient

universe u

/- The logarithmic threshold bounds the exponentially decaying term by half the target
accuracy. With `x = a / ε > 0`, the bound on the index gives
`exp (−2k / 3) ≤ 1 / (2 √(x² + x))` and `x √(1 + 1 / x) = √(x² + x)`.
For `a ≤ 0`, the decaying term is nonpositive. -/
#check (_root_.ReasLib.Optimization.RestartingGradient.scalar_term_le_half_of_log_threshold :
  ∀ {a ε : ℝ} (hε : 0 < ε) {k : ℕ},
    (3 / 2 : ℝ) * Real.log (2 * Real.sqrt (((a / ε) ^ 2) + a / ε)) ≤ (k : ℝ) →
    Real.exp (-(2 * (k : ℝ) / 3)) * a * Real.sqrt (1 + ε / a) ≤ ε / 2)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_21.lean
Text 4.2.21 specializes the auxiliary gradient bound using `δ = ε / (2 D²)`, where `D`
is the radius and `L₃` is the third-derivative Lipschitz bound. At
`x = L₃ D² / ε`, the scalar estimate bounds the decaying term by `ε / 2` at
each index satisfying the logarithmic threshold. Adding the explicit `ε / 2` remainder
gives the target gradient-norm bound. -/
#check (_root_.ReasLib.Optimization.RestartingGradient.gradient_norm_le_target_of_auxiliary_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L3 : NNReal) (D ε : ℝ) (yAux : ℕ → E)
    (hε : 0 < ε)
    (hbound :
      ∀ k : ℕ,
        ‖∇ f (yAux k)‖ ≤
          Real.exp (-(2 * (k : ℝ) / 3)) * (L3 : ℝ) * D ^ 2 *
              Real.sqrt (1 + ε / ((L3 : ℝ) * D ^ 2)) +
            ε / 2)
    (k : ℕ)
    (hk :
      (3 / 2 : ℝ) * Real.log
          (2 * Real.sqrt ((((L3 : ℝ) * D ^ 2 / ε) ^ 2) + (L3 : ℝ) * D ^ 2 / ε)) ≤
        (k : ℝ)),
    ‖∇ f (yAux k)‖ ≤ ε)
