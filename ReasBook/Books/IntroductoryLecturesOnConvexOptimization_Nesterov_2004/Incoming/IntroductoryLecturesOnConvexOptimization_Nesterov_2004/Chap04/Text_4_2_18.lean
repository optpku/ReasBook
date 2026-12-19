/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_23
import ReasLib.Optimization.Algorithms.CubicNewton.Rate

open scoped MinGradientNormAlongIterates

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_18.lean:
For accelerated cubic-Newton iterates, the sampled quantity is
`g_T^* = min_{1 ≤ k ≤ T} ‖∇ f (x k)‖`. With positive Hessian-Lipschitz constant `L3`,
nonnegative radius `D`, and `f xStar ≤ f (x T)`, the even-index objective gap and terminal
descent estimates give the inverse-square bound when `T = 3m + 2`. This index relation gives
`m + 2 = (T + 4) / 3` in the intermediate bound. -/
#check (_root_.CubicNewton.minGradientNorm_le_inverse_square_of_gap_and_drop :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : ℕ → E} {xStar : E} {m T : ℕ} {L3 D : NNReal}
    (hT : T = 3 * m + 2)
    (_ : 0 < (L3 : ℝ))
    (_ : f xStar ≤ f (x T))
    (_ :
      f (x (2 * m)) - f xStar ≤
        (9 * (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) / (4 * (m + 2 : ℝ) ^ (2 : ℕ)))
    (_ :
      f (x (2 * m)) - f (x T) ≥
        ((m + 2 : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (g[f; x; 1, T | (by omega)]) (3 / 2 : ℝ)),
    g[f; x; 1, T | (by omega)] ≤
      ((3 : ℝ) ^ (4 : ℕ) * (L3 : ℝ) * (D : ℝ) ^ (2 : ℕ)) /
        (Real.rpow 2 (4 / 3 : ℝ) * (T + 4 : ℝ) ^ (2 : ℕ)))

/- Comparing the even-index gap with the terminal drop first bounds `(g_T^*)^(3/2)`.
Raising the bound to the power `2 / 3` yields the estimate for any `1 ≤ T`. -/
#check (_root_.CubicNewton.minGradientNorm_le_of_gap_and_drop :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : ℕ → E} {xStar : E} {m T : ℕ} {L3 D : NNReal}
    (h1T : 1 ≤ T)
    (_ : 0 < (L3 : ℝ))
    (_ : f xStar ≤ f (x T))
    (_ :
      f (x (2 * m)) - f xStar ≤
        (9 * (L3 : ℝ) * (D : ℝ) ^ (3 : ℕ)) / (4 * (m + 2 : ℝ) ^ (2 : ℕ)))
    (_ :
      f (x (2 * m)) - f (x T) ≥
        ((m + 2 : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (g[f; x; 1, T | h1T]) (3 / 2 : ℝ)),
    g[f; x; 1, T | h1T] ≤
      Real.rpow
        (((27 : ℝ) * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * (D : ℝ) ^ (3 : ℕ)) /
          (4 * (m + 2 : ℝ) ^ (3 : ℕ)))
        (2 / 3 : ℝ))
