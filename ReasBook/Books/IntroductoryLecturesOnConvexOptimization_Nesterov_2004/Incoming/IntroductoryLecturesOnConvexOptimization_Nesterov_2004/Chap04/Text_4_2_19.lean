/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_23
import ReasLib.Optimization.Algorithms.CubicNewton.Rate

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_19.lean:
The accelerated cubic-Newton rate uses the sampled minimum gradient norm
`g⋆[m] = min_{1 ≤ k ≤ 4m} ‖∇ f (x k)‖`, the window quantity from Definition 2.23.
For `m ≥ 1` and a positive third-order Lipschitz constant `L₃`, the gap at `x (3 * m)`,
the descent to `x (4 * m)`, and the comparison `f xStar ≤ f (x (4 * m))` imply
`g⋆[m] ≤ 2^8 L₃ R₀² / (4m)^(8/3)`, with `R₀ = ‖x0 - xStar‖`.
The comparison holds, for example, when `xStar` is a global minimizer.
The two estimates apply to any iterate sequence satisfying these inequalities. -/
#check (_root_.CubicNewton.minGradientNorm_le_four_mul_window_rate :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : ℕ → E} {xStar : E} {m : ℕ} {L3 : NNReal} {x0 : E}
    (hm : 1 ≤ m)
    (hL3 : 0 < (L3 : ℝ))
    (hxStar4m : f xStar ≤ f (x (4 * m)))
    (hgap :
      f (x (3 * m)) - f xStar ≤
        (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((3 * m : ℝ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
    (hdrop :
      f (x (3 * m)) - f (x (4 * m)) ≥
        ((m : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ)),
    minGradientNormAlongIterates f x 1 (4 * m) (by omega) ≤
      ((2 : ℝ) ^ (8 : ℕ) * (L3 : ℝ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
        Real.rpow (4 * m : ℝ) (8 / 3 : ℝ))

/- Before simplifying the denominator, the same comparison and descent estimates
give `g⋆[m] ≤ (8 L₃^(3/2) R₀³ / (m² (3m + 1) (3m + 2)))^(2/3)`.
The gap at `x (3 * m)` bounds the drop, and division by the positive descent
coefficient bounds the `3 / 2` power of `g⋆[m]`. -/
#check (_root_.CubicNewton.minGradientNorm_le_four_mul_window_intermediate_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : ℕ → E} {xStar : E} {m : ℕ} {L3 : NNReal} {x0 : E}
    (hm : 1 ≤ m)
    (hL3 : 0 < (L3 : ℝ))
    (hxStar4m : f xStar ≤ f (x (4 * m)))
    (hgap :
      f (x (3 * m)) - f xStar ≤
        (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((3 * m : ℝ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
    (hdrop :
      f (x (3 * m)) - f (x (4 * m)) ≥
        ((m : ℝ) / (3 * Real.sqrt (L3 : ℝ))) *
          Real.rpow (minGradientNormAlongIterates f x 1 (4 * m) (by omega)) (3 / 2 : ℝ)),
    minGradientNormAlongIterates f x 1 (4 * m) (by omega) ≤
      Real.rpow
        ((8 * Real.rpow (L3 : ℝ) (3 / 2 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((m : ℝ) ^ (2 : ℕ) * ((3 * m : ℝ) + 1) * ((3 * m : ℝ) + 2)))
        (2 / 3 : ℝ))
