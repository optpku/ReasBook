/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.PrimalDualGap

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Theorem_6_8.lean
Theorem 6.8 gives the excessive-gap rate along scheme `(6.2.37)`. If the scheme yields
`f_{μ₂,k}(\bar x_k) ≤ φ(\bar u_k)` with `μ₂,k = 4 L₂(φ) / ((k + 1) (k + 2))`, and the
smoothing family satisfies `f(x) - μ₂ D₂ ≤ f_{μ₂}(x)` for every `μ₂` and `x`, then
`f(\bar x_k) - φ(\bar u_k) ≤ 4 L₂(φ) D₂ / ((k + 1) (k + 2))` for every integer `k ≥ 0`.

Specialize the lower smoothing estimate at `μ₂ = μ₂,k` and `x = \bar x_k`, combine it with
the stagewise scheme inequality to eliminate the smoothed value, and rearrange.
-/
#check (_root_.ReasLib.Optimization.Duality.gap_le_inverse_quadratic_of_smoothed_le :
    ∀ {X : Type u} {U : Type v} {f : X → ℝ} {φ : U → ℝ} {fμ₂ : ℝ → X → ℝ}
      {barx : ℕ → X} {baru : ℕ → U} {L2phi D2 : ℝ}
      (happrox : ∀ μ₂ x, f x - μ₂ * D2 ≤ fμ₂ μ₂ x)
      (hscheme : ∀ k : ℕ,
        fμ₂ ((4 * L2phi) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) (barx k) ≤ φ (baru k))
      (k : ℕ),
      f (barx k) - φ (baru k) ≤
        (4 * L2phi * D2) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))
